#!/usr/bin/env python3
"""Evidence package for a finished desktop run (standard library only).

Run after the sweep, on the machine that ran it, or later on any machine
against a returned results directory:

  collect_evidence.py --workdir ~/lattice-aggregation-desktop [--extra REPORT.json ...]
  collect_evidence.py --results DIR --no-build-info     (re-verify a returned tarball)

It writes, into the results directory:

  build.json          what ran: repository and MP-SPDZ commits (with -dirty and a
                      hash of the local diff), the applied patches, SHA-256 of every
                      MP-SPDZ machine and Rust binary, CONFIG.mine, and the compiler,
                      rustc, cargo, Python and OpenSSL versions
  verification.jsonl  every signature in runs/*.json and in the --extra reports,
                      checked by each available verifier: RustCrypto `ml-dsa` (via
                      committee_signing_reference) and OpenSSL's ML-DSA-65 (3.5 or
                      later) are independent implementations; the Python reference is
                      this repository's own code and is listed as such. A tampered
                      copy of the first signature is checked too (negative control:
                      every verifier must reject it). A verifier that is not available
                      is recorded as unavailable, not skipped silently.
  SHA256SUMS          SHA-256 of every file in the results directory
  evidence-<host>-<date>.tar.gz   all of the above, with its own SHA-256 printed
"""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import platform
import re
import shutil
import socket
import subprocess
import sys
import tarfile
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
# SubjectPublicKeyInfo prefix for a 1,952-byte ML-DSA-65 public key (OID 2.16.840.1.101.3.4.3.18)
MLDSA65_SPKI_PREFIX = bytes.fromhex("308207b2300b0609608648016503040312038207a100")
MLDSA65_PK_BYTES = 1952


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run(cmd, **kw):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=120, **kw)
        return r.returncode, (r.stdout + r.stderr).strip()
    except (OSError, subprocess.TimeoutExpired) as e:
        return None, str(e)


def first_line(cmd):
    code, out = run(cmd)
    return out.splitlines()[0] if code == 0 and out else None


def git_state(path):
    if not (pathlib.Path(path) / ".git").exists():
        return None
    _, head = run(["git", "-C", str(path), "rev-parse", "HEAD"])
    _, diff = run(["git", "-C", str(path), "diff", "HEAD"])
    _, status = run(["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"])
    return {"commit": head, "dirty": bool(status),
            "diff_sha256": hashlib.sha256(diff.encode()).hexdigest() if status else None,
            "modified_files": [line[3:] for line in status.splitlines()] if status else []}


def find_openssl(explicit=None):
    """An openssl binary that knows ML-DSA-65, or None."""
    candidates = [explicit] if explicit else []
    candidates += ["/opt/homebrew/opt/openssl@3/bin/openssl", "/usr/local/opt/openssl@3/bin/openssl",
                   shutil.which("openssl")]
    for c in candidates:
        if c and os.access(c, os.X_OK):
            code, out = run([c, "list", "-signature-algorithms"])
            if code == 0 and "ML-DSA-65" in out:
                return c
    return None


def build_info(workdir, repo, mp, openssl):
    info = {"collected_at": datetime.datetime.now().isoformat(timespec="seconds"),
            "host": socket.gethostname().split(".")[0], "system": platform.platform(),
            "machine": platform.machine(), "python": platform.python_version(),
            "repo": git_state(repo) if repo else None, "mpspdz": git_state(mp) if mp else None}
    if repo:
        patches = sorted((pathlib.Path(repo) / "mpc" / "mp-spdz-patches").glob("*.patch"))
        info["patches_in_repo"] = {p.name: sha256_file(p) for p in patches}
        if mp:
            applied = {}
            for p in patches:
                code, _ = run(["git", "-C", str(mp), "apply", "--reverse", "--check", str(p)])
                applied[p.name] = code == 0
            info["patches_applied"] = applied
        bins = {}
        for name in ("committee_signing_reference", "custody_churn_demo", "latagg-checkpoint"):
            f = pathlib.Path(repo) / "target" / "debug" / name
            if f.exists():
                bins[name] = sha256_file(f)
        info["rust_binaries_sha256"] = bins
        tc = pathlib.Path(repo) / "rust-toolchain.toml"
        info["rust_toolchain_file"] = tc.read_text() if tc.exists() else None
    if mp:
        mp = pathlib.Path(mp)
        info["mpspdz_machines_sha256"] = {f.name: sha256_file(f) for f in sorted(mp.glob("*.x"))}
        for lib in ("libSPDZ.so", "libFHE.so"):
            if (mp / lib).exists():
                info.setdefault("mpspdz_libraries_sha256", {})[lib] = sha256_file(mp / lib)
        config = mp / "CONFIG.mine"
        info["mpspdz_config_mine"] = config.read_text() if config.exists() else None
        cxx = re.search(r"^CXX\s*=\s*(\S+)", info["mpspdz_config_mine"] or "", re.M)
        info["cxx"] = first_line([cxx.group(1) if cxx else "c++", "--version"])
    info["rustc"] = first_line(["rustc", "--version"])
    info["cargo"] = first_line(["cargo", "--version"])
    info["openssl_mldsa"] = first_line([openssl, "version"]) if openssl else "unavailable"
    info["system_openssl"] = first_line(["openssl", "version"])
    info["workdir"] = str(workdir) if workdir else None
    return info


def signatures_in(path):
    """(label, public key hex, message hex, signature hex) found in one report."""
    try:
        r = json.loads(pathlib.Path(path).read_text())
    except (OSError, json.JSONDecodeError):
        return []
    out = []
    if r.get("signature") and r.get("public_key") and r.get("message_hex"):
        out.append((pathlib.Path(path).name, r["public_key"], r["message_hex"], r["signature"]))
    for e in r.get("epochs") or []:  # custody_churn_run.py
        s = e.get("sign") or {}
        if s.get("signature") and r.get("public_key"):
            out.append((f"{pathlib.Path(path).name}#epoch{e['epoch']}", r["public_key"], s["message_hex"],
                        s["signature"]))
    return out


class Verifiers:
    def __init__(self, repo, openssl):
        self.reference = pathlib.Path(repo) / "target" / "debug" / "committee_signing_reference" if repo else None
        if self.reference and not self.reference.exists():
            self.reference = None
        self.openssl = openssl
        self.python_ref = None
        if repo:
            sys.path.insert(0, str(pathlib.Path(repo) / "scripts" / "committee_signing"))
            try:
                import mldsa65_ref  # noqa: PLC0415
                self.python_ref = mldsa65_ref
            except ImportError:
                pass

    def rustcrypto(self, pk, msg, sig):
        if not self.reference:
            return "unavailable"
        code, _ = run([str(self.reference), "verify", "--public-key", pk.hex(), "--message", msg.hex(),
                       "--signature", sig.hex()])
        return code == 0

    def openssl_mldsa(self, pk, msg, sig):
        if not self.openssl:
            return "unavailable"
        if len(pk) != MLDSA65_PK_BYTES:
            return False
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "pk.der").write_bytes(MLDSA65_SPKI_PREFIX + pk)
            (d / "msg").write_bytes(msg)
            (d / "sig").write_bytes(sig)
            code, _ = run([self.openssl, "pkeyutl", "-verify", "-pubin", "-keyform", "DER", "-inkey",
                           str(d / "pk.der"), "-rawin", "-in", str(d / "msg"), "-sigfile", str(d / "sig")])
        return code == 0

    def python(self, pk, msg, sig):
        if not self.python_ref:
            return "unavailable"
        try:
            return bool(self.python_ref.verify(pk, msg, sig))
        except Exception:  # a malformed signature
            return False

    def all(self, pk, msg, sig):
        return {"rustcrypto_ml_dsa": self.rustcrypto(pk, msg, sig),
                "openssl_ml_dsa": self.openssl_mldsa(pk, msg, sig),
                "python_reference_own_code": self.python(pk, msg, sig)}


def verify_all(results, extras, verifiers):
    rows = []
    sources = sorted((results / "runs").glob("*.json")) if (results / "runs").exists() else []
    sources += [pathlib.Path(e) for e in extras]
    found = [s for src in sources for s in signatures_in(src)]
    for label, pk_hex, msg_hex, sig_hex in found:
        pk, msg, sig = bytes.fromhex(pk_hex), bytes.fromhex(msg_hex), bytes.fromhex(sig_hex)
        v = verifiers.all(pk, msg, sig)
        independent = [v["rustcrypto_ml_dsa"], v["openssl_ml_dsa"]]
        rows.append({"source": label, "signature_sha256": hashlib.sha256(sig).hexdigest(),
                     "public_key_sha256": hashlib.sha256(pk).hexdigest(), **v,
                     "independent_verifiers_run": sum(1 for x in independent if x != "unavailable"),
                     "accepted_by_all_available": all(x is True for x in v.values() if x != "unavailable")})
    if found:
        label, pk_hex, msg_hex, sig_hex = found[0]
        bad = bytearray(bytes.fromhex(sig_hex))
        bad[len(bad) // 2] ^= 0x01
        v = verifiers.all(bytes.fromhex(pk_hex), bytes.fromhex(msg_hex), bytes(bad))
        rows.append({"source": f"negative-control (one bit flipped in {label})", **v,
                     "rejected_by_all_available": all(x is False for x in v.values() if x != "unavailable")})
    return rows


def write_sums(results):
    lines = []
    for f in sorted(p for p in results.rglob("*") if p.is_file()):
        rel = f.relative_to(results).as_posix()
        if rel == "SHA256SUMS" or rel.endswith(".tar.gz"):
            continue
        lines.append(f"{sha256_file(f)}  {rel}")
    (results / "SHA256SUMS").write_text("\n".join(lines) + "\n")
    return len(lines)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--workdir", help="installer workdir (results/, mp-spdz/, lattice-aggregation/)")
    ap.add_argument("--results", help="results directory (default: <workdir>/results)")
    ap.add_argument("--repo", help="repository checkout (default: <workdir>/lattice-aggregation, else this one)")
    ap.add_argument("--mpspdz", help="MP-SPDZ directory (default: <workdir>/mp-spdz)")
    ap.add_argument("--extra", action="append", default=[], help="another report with signatures to verify")
    ap.add_argument("--openssl", default=None, help="an openssl with ML-DSA-65 (3.5 or later)")
    ap.add_argument("--no-build-info", action="store_true", help="re-verify only (for a returned tarball)")
    ap.add_argument("--no-tarball", action="store_true")
    args = ap.parse_args(argv)
    workdir = pathlib.Path(args.workdir).expanduser().resolve() if args.workdir else None
    if not (workdir or args.results):
        ap.error("give --workdir or --results")
    results = pathlib.Path(args.results).expanduser().resolve() if args.results else workdir / "results"
    repo = pathlib.Path(args.repo).resolve() if args.repo else (
        workdir / "lattice-aggregation" if workdir and (workdir / "lattice-aggregation").exists() else HERE.parents[1])
    mp = pathlib.Path(args.mpspdz).resolve() if args.mpspdz else (
        workdir / "mp-spdz" if workdir and (workdir / "mp-spdz").exists() else None)
    if not results.is_dir():
        ap.error(f"no results directory {results}")
    openssl = find_openssl(args.openssl)
    for e in args.extra:  # keep the extra reports inside the package
        dest = results / "extra" / pathlib.Path(e).name
        dest.parent.mkdir(exist_ok=True)
        if pathlib.Path(e).resolve() != dest.resolve():
            shutil.copy(e, dest)
    extras = sorted((results / "extra").glob("*.json")) if (results / "extra").exists() else []

    if not args.no_build_info:
        (results / "build.json").write_text(json.dumps(build_info(workdir, repo, mp, openssl), indent=1))
        print(f"build.json: repo {((json.loads((results / 'build.json').read_text()).get('repo') or {}).get('commit'))}")
    rows = verify_all(results, extras, Verifiers(repo, openssl))
    name = "verification.jsonl" if not args.no_build_info else "verification-recheck.jsonl"
    (results / name).write_text("".join(json.dumps(r) + "\n" for r in rows))
    sigs = [r for r in rows if "signature_sha256" in r]
    control = [r for r in rows if r["source"].startswith("negative-control")]
    print(f"{name}: {len(sigs)} signatures; accepted by every available verifier: "
          f"{sum(r['accepted_by_all_available'] for r in sigs)}; independent verifiers per signature: "
          f"{sorted({r['independent_verifiers_run'] for r in sigs})}; OpenSSL ML-DSA: "
          f"{openssl or 'unavailable'}")
    if control:
        print(f"negative control rejected by every available verifier: {control[0]['rejected_by_all_available']}")
    n = write_sums(results)
    print(f"SHA256SUMS: {n} files")
    ok = all(r["accepted_by_all_available"] for r in sigs) and all(r["rejected_by_all_available"] for r in control)
    if not args.no_tarball:
        tag = "evidence-recheck" if args.no_build_info else "evidence"
        tarball = results.parent / (f"{tag}-{results.parent.name}-{socket.gethostname().split('.')[0]}-"
                                    f"{datetime.date.today().isoformat()}.tar.gz")
        with tarfile.open(tarball, "w:gz") as tar:
            tar.add(results, arcname=results.name)
        print(f"package: {tarball}\nsha256:  {sha256_file(tarball)}")
    print("EVIDENCE OK" if ok else "EVIDENCE CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
