#!/usr/bin/env python3
"""A stand-in Dytallix node RPC for member development. DEVELOPMENT ONLY: it serves what it
is told, verifies nothing, and admits every transaction.

It answers the CometBFT URI calls a dytallix member makes (member.py): status,
abci_query?path="/tower/status" or "/tower/keys", block?height=, validators?height=&page=
&per_page= (pages as CometBFT cuts them), and broadcast_tx_sync?tx=0x.. (recorded, answered
code 0). Factored out of the member tests' StubNode, which subclasses it.

  dev_node.py --state NODE.json [--port 0] [--host 127.0.0.1]

NODE.json is read on every request, so it can be edited while the node runs:
  {"network": CHAIN_ID, "latest_block_height": H, "tower": {.. /tower/status ..},
   "keys": {.. /tower/keys ..} or null (then /tower/keys is an RPC error),
   "blocks": {"H": PATH_TO_BLOCK_JSON, ...}, "validators": {"H": PATH_TO_VALIDATORS_JSON}}
A member certifying height h reads blocks h, h+1 and h+2 and the sets at h and h+1 (block
h+2's LastCommit authenticates header h+1, P2-R69); fixture_state() gives those entries
for captured fixtures.
Every broadcast transaction is appended to NODE.json.txs (one hex line each). The
listening URL is printed as one JSON line {"url": ...}.
"""
import argparse
import base64
import http.server
import json
import pathlib
import threading
import urllib.parse


def fixture_state(directory, name, height):
    """The "blocks" and "validators" entries of NODE.json serving a certificate at `height`
    from the captured fixtures NAME-{header,block,validators}.json in `directory`: block h is
    NAME-header, h+1 NAME-block, h+2 NAME-next-block, the sets at h and h+1 NAME-validators and
    NAME-next-validators. Without NAME-next-* files, block h+2 and the set at h+1 come from the
    fixture at h+1 (h<h+1>-block, h<h+1>-validators). Paths are absolute strings; a missing
    file raises FileNotFoundError (a node that cannot serve h+2 cannot have h certified)."""
    directory = pathlib.Path(directory).resolve()
    nxt = f"{name}-next-" if (directory / f"{name}-next-block.json").exists() else f"h{height + 1}-"

    def path(file):
        p = directory / file
        if not p.is_file():
            raise FileNotFoundError(f"fixture {p} not found")
        return str(p)

    return {"blocks": {str(height): path(f"{name}-header.json"),
                       str(height + 1): path(f"{name}-block.json"),
                       str(height + 2): path(f"{nxt}block.json")},
            "validators": {str(height): path(f"{name}-validators.json"),
                           str(height + 1): path(f"{nxt}validators.json")}}


class DevNode:
    """An in-process node: set network, latest, tower, keys, files {("block", h): bytes} and
    validators {h: parsed validators body}; `raw` overrides any method with a fixed body."""

    def __init__(self, network, latest=0, tower=None, keys=None, files=None, validators=None,
                 host="127.0.0.1", port=0):
        self.network = network
        self.latest = latest
        self.tower = tower
        self.keys = keys
        self.files = files or {}
        self.validators = validators or {}
        self.page_size = 30          # CometBFT's default per_page
        self.ignore_page = False     # a node that serves page 1 whatever is asked
        self.drop_validator = False  # a node that reports total N but serves N - 1
        self.page_hook = None        # page_hook(page, result) -> result, served with 200
        self.raw = {}                # method -> raw body bytes, served with 200
        self.seen = []
        self.txs = []
        node = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                url = urllib.parse.urlsplit(self.path)
                q = {k: v[0] for k, v in urllib.parse.parse_qs(url.query).items()}
                node.seen.append((url.path, q))
                body = node.answer(url.path.strip("/"), q)
                # as CometBFT's URI interface (and the pqc-http-adapter): a JSON-RPC error is HTTP 500
                try:
                    parsed = json.loads(body)
                    is_error = isinstance(parsed, dict) and "error" in parsed
                except (ValueError, RecursionError):  # a test's malformed body is served as is
                    is_error = False
                self.send_response(500 if is_error else 200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

        self.server = http.server.ThreadingHTTPServer((host, port), Handler)
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()
        self.url = f"http://{host}:{self.server.server_address[1]}"

    def close(self):
        self.server.shutdown()
        self.server.server_close()

    @staticmethod
    def ok(result):
        return json.dumps({"jsonrpc": "2.0", "id": -1, "result": result}).encode()

    @staticmethod
    def error(message):
        return json.dumps({"jsonrpc": "2.0", "id": -1,
                           "error": {"code": -32603, "message": message, "data": ""}}).encode()

    def refresh(self):
        """Hook: the command-line node reloads its state file here."""

    def answer(self, method, q):
        self.refresh()
        if method in self.raw:
            return self.raw[method]
        if method == "status":
            return self.ok({"node_info": {"network": self.network},
                            "sync_info": {"latest_block_height": str(self.latest)}})
        if method == "abci_query":
            served = {'"/tower/status"': self.tower, '"/tower/keys"': self.keys}.get(q.get("path"))
            if served is None:
                return self.error(f"unexpected query {q}")
            value = base64.b64encode(json.dumps(served).encode()).decode()
            return self.ok({"response": {"code": 0, "log": "", "value": value}})
        if method == "block":
            body = self.files.get(("block", int(q.get("height", 0))))
            return body if body is not None else self.error("height not available")
        if method == "validators":
            validators = self.validators_at(int(q.get("height", 0)))
            if validators is None:
                return self.error("height not available")
            result = validators["result"]
            vals = result["validators"][:-1] if self.drop_validator else result["validators"]
            per_page = min(int(q.get("per_page", 30)), 100, self.page_size)
            page = 1 if self.ignore_page else int(q.get("page", 1))
            chunk = vals[(page - 1) * per_page: page * per_page]
            if not chunk:
                return self.error(f"page should be within [1, {page - 1}] range, given {page}")
            served = {"block_height": result["block_height"], "validators": chunk,
                      "count": str(len(chunk)), "total": result["total"]}
            if self.page_hook is not None:
                served = self.page_hook(page, json.loads(json.dumps(served)))
            return self.ok(served)
        if method == "broadcast_tx_sync":
            tx = q.get("tx", "")
            self.txs.append(tx)
            self.record(tx)
            return self.ok({"code": 0, "log": "", "hash": "DEV"})
        return self.error(f"unknown method {method}")

    def record(self, tx):
        """Hook: the command-line node appends each transaction to a file."""

    def validators_at(self, height):
        """The parsed validators?height= body served at `height`, or None."""
        return self.validators.get(height)


class FileNode(DevNode):
    """DevNode whose network, head, tower, keys, blocks and validators come from a JSON file
    reread on every request."""

    def __init__(self, state, **kw):
        self.state_path = pathlib.Path(state).resolve()
        self.lock = threading.Lock()
        super().__init__(network="", **kw)
        self.refresh()

    def refresh(self):
        cfg = json.loads(self.state_path.read_text())
        base = self.state_path.parent
        self.network = cfg["network"]
        self.latest = int(cfg.get("latest_block_height", 0))
        self.tower, self.keys = cfg.get("tower"), cfg.get("keys")
        self.files = {("block", int(h)): (base / p).read_bytes() for h, p in cfg.get("blocks", {}).items()}
        self.validators = {int(h): json.loads((base / p).read_text())
                           for h, p in cfg.get("validators", {}).items()}

    def record(self, tx):
        with self.lock, open(str(self.state_path) + ".txs", "a") as f:
            f.write(tx + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--state", required=True)
    ap.add_argument("--host", default="127.0.0.1")
    ap.add_argument("--port", type=int, default=0)
    args = ap.parse_args()
    node = FileNode(args.state, host=args.host, port=args.port)
    print(json.dumps({"url": node.url}), flush=True)
    try:
        node.thread.join()
    except KeyboardInterrupt:
        node.close()


if __name__ == "__main__":
    main()
