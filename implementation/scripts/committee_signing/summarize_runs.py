#!/usr/bin/env python3
"""Write artifacts/committee-signing-prototype/summary.md from the run reports.

Each report (runs/*.json, handover/*.json) is written by
run_committee_signing.py --report and holds only public data: the public key,
the message, the per-attempt c~ and accept bit, the signature, the key check's
outcome, and MP-SPDZ's traffic counts.

Usage: summarize_runs.py [artifact dir]
"""
import json
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]
ARTIFACTS = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else REPO / "artifacts" / "committee-signing-prototype"


def mean(values):
    return sum(values) / len(values)


def key_setup(r):
    if "keygen" in r:
        return "dealerless"
    return "handover" if "handover" in r else "dealer"


def handover_table():
    files = sorted((ARTIFACTS / "handover").glob("*.json"))
    runs = sorted((ARTIFACTS / "runs").glob("*.json"))
    rows = [(f.stem, json.loads(f.read_text())) for f in files]
    rows += [(f.stem, r) for f in runs for r in [json.loads(f.read_text())] if "handover" in r]
    if not rows:
        return []
    lines = [
        "",
        "## Handover key check",
        "",
        "Each row is one handover into the committee MPC. In a corrupt scenario one",
        "dealer deviates, and the run ends after the check. The residual",
        "A s1' + s2' - t is opened in full; the six range sums are opened only if it",
        "is zero.",
        "",
        "| Run | Parties | Scenario | Residual nonzero | Range sums opened (nonzero) "
        "| Accepted | As predicted | MB/party | Rounds |",
        "| --- | ---: | --- | ---: | ---: | --- | --- | ---: | ---: |",
    ]
    for name, r in sorted(rows, key=lambda x: (x[1]["handover"]["scenario"] != "honest", x[1]["parties"], x[0])):
        h = r["handover"]
        m = next(m for m in r["measurements"] if m["phase"] == "handover")
        predicted = h["residual_matches_prediction"] and h["accepted"] == h["expected_accept"]
        lines.append(
            f"| `{name}` | {r['parties']} | {h['scenario']} | {h['residual_nonzero']:,} | "
            f"{h['range_sums_opened']} ({h['range_sums_nonzero']}) | {'yes' if h['accepted'] else 'no'} | "
            f"{'yes' if predicted else 'NO'} | {m['per_party_mb']:.1f} | {m['rounds']:,} |")
    lines += [
        "",
        "- **offset:** the dealer adds a uniform vector; every residual coefficient is",
        "  nonzero, and equals the value predicted from the deviation alone.",
        "- **shift:** the dealer moves coefficient 0 of s2 by +1, which a check with",
        "  a secret t0 could not detect. The residual is that unit vector for both",
        "  keys. A check with a secret t0 would have accepted the shift for one key",
        "  and rejected it for the other, which reveals whether that coefficient of s2",
        "  equals eta.",
        "- **consistent:** the dealer shifts s1 and compensates in s2, so the residual",
        "  is zero; the range sums are nonzero and the key is rejected.",
    ]
    return lines


def main():
    reports = sorted((ARTIFACTS / "runs").glob("*.json"),
                     key=lambda f: (json.loads(f.read_text())["parties"], f.name))
    lines = [
        "# Committee signing prototype: run summary",
        "",
        "Each run is one ML-DSA-65 signature. It was computed inside an MP-SPDZ ATLAS",
        "committee (semi-honest, honest majority), with all parties on one host (an",
        "8-core Apple Silicon Mac with 16 GB). Traffic is MP-SPDZ's global data count",
        "divided by the number of parties; wall times are not network figures.",
        "",
        "| Run | Parties | Key setup | Mode | Attempts | Rejected | MB/party per attempt "
        "| MB/party per signature | Rounds per attempt | Peak RSS per party (MB) | Verified |",
        "| --- | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    signatures = attempts = rejected = 0
    for f in reports:
        r = json.loads(f.read_text())
        ms = r["measurements"]
        a = [m for m in ms if m["phase"] == "a"]
        b = [m for m in ms if m["phase"] == "b"]
        per_attempt = mean([m["per_party_mb"] for m in a]) + mean([m["per_party_mb"] for m in b])
        rounds = mean([m["rounds"] for m in a]) + mean([m["rounds"] for m in b])
        rej = sum(1 for x in r["attempts"] if not x["accept"])
        checks = []
        if r["python_verify"]:
            checks.append("Python reference")
        if r["rustcrypto_verify"]:
            checks.append("RustCrypto `ml-dsa`")
        if r.get("signature_matches_reference"):
            checks.append("byte-identical to the FIPS 204 reference")
        lines.append(
            f"| `{f.stem}` | {r['parties']} | {key_setup(r)} | "
            f"{r['mode']} | {len(r['attempts'])} | {rej} | "
            f"{per_attempt:.1f} | {sum(m['per_party_mb'] for m in ms):.1f} | {rounds:,.0f} | "
            f"{max(m['max_rss_mb'] for m in ms):.0f} | {', '.join(checks)} |")
        signatures += 1
        attempts += len(r["attempts"])
        rejected += rej
    lines += [
        "",
        f"Totals: {signatures} signatures, {attempts} attempts, {rejected} natural rejections.",
        "",
        "- **Audit mode.** Party 0 supplies the FIPS 204 `ExpandMask` output, and the",
        "  orchestrator asserts that every `c~`, every accept bit and the signature equal",
        "  the reference.",
        "- **Random mode.** The mask is sampled inside the MPC, and no process outside",
        "  the MPC holds it.",
        "- **Per attempt, only `c~` and the accept bit left the MPC.** `z` and `h` left",
        "  it only for the accepted attempt.",
        "",
        "- **Key setup.** `dealerless`: the committee generates the key inside the MPC",
        "  and opens only rho and t = A s1 + s2; no party ever holds s1 or s2.",
        "  `dealer`: a trusted dealer hands additive shares of (s1, s2)",
        "  to the members. `handover`: the dealer Shamir-shares the key to 5 dealers,",
        "  3 of them reshare it to the committee, and the committee checks it inside",
        "  the MPC against t = t1 * 2^d + t0 before adopting it. MB per signature",
        "  includes the key setup.",
        "",
        "`script_tests/test_committee_signing_prototype.py` re-verifies every committed",
        "signature against its public key and message.",
    ]
    lines += handover_table()
    (ARTIFACTS / "summary.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
