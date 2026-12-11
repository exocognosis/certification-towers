"""Where the committee's parties run: one MP-SPDZ directory, or several hosts.

A hosts file (JSON) lists the hosts. Each entry gives the MP-SPDZ directory
on that host, the address the other parties reach it at, how to reach it
(an ssh target, or none for a directory on this machine) and its parties:

    {"hosts": [
      {"root": "/opt/mp-spdz", "address": "10.0.0.2", "ssh": "user@10.0.0.2", "parties": "0-20"},
      {"root": "/opt/mp-spdz", "address": "10.0.0.3", "ssh": "user@10.0.0.3", "parties": "21-41"}
    ]}

The orchestrator compiles in its own MP-SPDZ directory and copies the
bytecode, the certificates and each run's public inputs to every host. Each
party's private inputs and persistence file stay on that party's host. Hosts
without "ssh" are directories on this machine; that is how the multi-host
path is tested on one machine.

Certificates are generated centrally (MP-SPDZ's Scripts/setup-ssl.sh) and
each host gets every party's certificate and its own parties' keys. That is
a test set-up: in a deployment each member would make its own key.
"""
import json
import pathlib
import platform
import re
import shlex
import shutil
import subprocess


def parse_parties(spec):
    """'0-20,25' -> [0, 1, ..., 20, 25]"""
    out = []
    for part in str(spec).split(","):
        lo, _, hi = part.strip().partition("-")
        out += list(range(int(lo), int(hi or lo) + 1))
    return out


class Host:
    def __init__(self, root, address="127.0.0.1", ssh=None, parties=()):
        self.root = str(pathlib.Path(root).resolve()) if ssh is None else str(root)
        self.address = address
        self.ssh = ssh
        self.parties = list(parties)
        self._system = None

    def __repr__(self):
        return f"Host({self.ssh or 'local'}:{self.root}, parties {self.parties[0]}-{self.parties[-1]})"

    # --- commands --------------------------------------------------------------

    def _argv(self, argv, env=None):
        """The command as run on this host, in its MP-SPDZ directory."""
        if self.ssh is None:
            return list(argv)
        assignments = " ".join(f"{k}={shlex.quote(v)}" for k, v in (env or {}).items())
        remote = f"cd {shlex.quote(self.root)} && env {assignments} " + " ".join(shlex.quote(a) for a in argv)
        return ["ssh", "-o", "BatchMode=yes", self.ssh, remote]

    def library_env(self):
        return {"DYLD_LIBRARY_PATH": f"{self.root}:{self.root}/local/lib",
                "LD_LIBRARY_PATH": f"{self.root}:{self.root}/local/lib",
                "PATH": "/usr/bin:/bin:/usr/sbin:/sbin"}

    def popen(self, argv, env):
        if self.ssh is None:
            return subprocess.Popen(argv, cwd=self.root, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        return subprocess.Popen(self._argv(argv, env), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def run(self, argv, input_text=None):
        if self.ssh is None:
            return subprocess.run(argv, cwd=self.root, input=input_text, text=True,
                                  capture_output=True, check=True).stdout
        return subprocess.run(self._argv(argv), input=input_text, text=True,
                              capture_output=True, check=True).stdout

    def system(self):
        if self._system is None:
            self._system = platform.system() if self.ssh is None else self.run(["uname"]).strip()
        return self._system

    def time_prefix(self):
        return ["/usr/bin/time", "-l"] if self.system() == "Darwin" else ["/usr/bin/time", "-v"]

    # --- files --------------------------------------------------------------------

    def write_text(self, rel, text):
        if self.ssh is None:
            path = pathlib.Path(self.root) / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        else:
            self.run(["sh", "-c", f"mkdir -p {shlex.quote(str(pathlib.Path(rel).parent))} && "
                                  f"cat > {shlex.quote(rel)}"], input_text=text)

    def same_file(self, local_root, rel):
        """True if the host already has the file local_root/rel, byte for byte."""
        src = pathlib.Path(local_root) / rel
        if self.ssh is None:
            dst = pathlib.Path(self.root) / rel
            return dst.exists() and dst.read_bytes() == src.read_bytes()
        try:
            remote = self.run(["sh", "-c", f"cksum < {shlex.quote(rel)}"]).split()[:2]
        except subprocess.CalledProcessError:
            return False
        local = subprocess.run(["cksum"], stdin=open(src, "rb"), capture_output=True,
                               check=True).stdout.decode().split()[:2]
        return remote == local

    def push(self, local_root, rels):
        """Copy files from the orchestrator's MP-SPDZ directory; returns those copied."""
        copied = [rel for rel in rels if not self.same_file(local_root, rel)]
        for rel in copied:
            src = pathlib.Path(local_root) / rel
            if self.ssh is None:
                dst = pathlib.Path(self.root) / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
            else:
                self.run(["sh", "-c", f"mkdir -p {shlex.quote(str(pathlib.Path(rel).parent))}"])
                subprocess.run(["scp", "-q", "-o", "BatchMode=yes", str(src), f"{self.ssh}:{self.root}/{rel}"],
                               check=True)
        return copied

    def rehash(self, directory="Player-Data"):
        """Rebuild the certificate hash links that MP-SPDZ's TLS set-up looks up.

        Each tool is tried until the links exist: macOS's LibreSSL exits 0 on
        `openssl rehash` without doing anything (its command is `certhash`)."""
        self.run(["sh", "-c", f"rm -f {directory}/*.0; "
                              f"for tool in '/opt/homebrew/opt/openssl@3/bin/openssl rehash' 'openssl rehash' "
                              f"'openssl certhash' c_rehash /opt/homebrew/opt/openssl@3/bin/c_rehash; do "
                              f"$tool {directory} > /dev/null 2>&1; "
                              f"ls {directory}/*.0 > /dev/null 2>&1 && exit 0; done; "
                              f"echo 'no certificate hash links in {directory}' >&2; exit 1"])

    def scrub(self, rels):
        """Overwrite with zeros, then delete."""
        script = "for f in " + " ".join(shlex.quote(r) for r in rels) + \
            "; do if [ -f \"$f\" ]; then dd if=/dev/zero of=\"$f\" bs=1 count=$(wc -c < \"$f\") " \
            "conv=notrunc 2>/dev/null; rm -f \"$f\"; fi; done"
        self.run(["sh", "-c", script])


def load(path, parties):
    """Hosts from a hosts file, checked to cover parties 0 .. parties - 1 exactly once."""
    spec = json.loads(pathlib.Path(path).read_text())
    hosts = [Host(h["root"], h.get("address", "127.0.0.1"), h.get("ssh"), parse_parties(h["parties"]))
             for h in spec["hosts"]]
    covered = sorted(p for h in hosts for p in h.parties)
    if covered != list(range(parties)):
        raise ValueError(f"the hosts file must place parties 0..{parties - 1} once each, not {covered}")
    return hosts


def max_rss_mb(stderr):
    """Peak memory from /usr/bin/time: -l (macOS, bytes) or -v (Linux, kilobytes)."""
    m = re.search(r"(\d+)\s+maximum resident set size", stderr)
    if m:
        return int(m.group(1)) / 2 ** 20
    m = re.search(r"Maximum resident set size \(kbytes\): (\d+)", stderr)
    return int(m.group(1)) / 2 ** 10 if m else None


def cpu_seconds(stderr):
    """User plus system CPU seconds from /usr/bin/time: -l (macOS) or -v (Linux)."""
    m = re.search(r"([\d.]+)\s+real\s+([\d.]+)\s+user\s+([\d.]+)\s+sys", stderr)
    if m:
        return float(m.group(2)) + float(m.group(3))
    user = re.search(r"User time \(seconds\): ([\d.]+)", stderr)
    system = re.search(r"System time \(seconds\): ([\d.]+)", stderr)
    return float(user.group(1)) + float(system.group(1)) if user and system else None
