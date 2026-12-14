#!/usr/bin/env python3
"""Lean declaration counts for lean/ and lean-games/, from the committed sources.

Run:  python3 -I lean_counts.py

Two counts per tree, both stated in the papers and the README:

* source: `theorem` / `lemma` declarations written in the .lean files (comments removed,
  attributes and private/protected modifiers allowed), plus `sorry`, `admit` and `native_decide`
  occurrences outside comments, which must all be 0.
* audited: the number of theorem constants that the axiom audits print
  (`lake env lean AxiomAudit.lean` in lean/, `lake env lean Audit.lean` in lean-games/),
  every one checked to use only propext, Classical.choice and Quot.sound. This count is
  larger than the source count because it also includes the equation lemmas that Lean
  generates (for example `F.eq_def`). It needs a Lean toolchain, so it is recorded in
  AUDITED below with the date it was last run, not recomputed here.

lean/CertTowers/GaussMoments.lean is not imported by the library root, so neither
`lake build` nor AxiomAudit.lean covers it; it is checked on its own with
`lake env lean CertTowers/GaussMoments.lean` (7 public theorems, standard axioms only).
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..")

# Output of the axiom audits, last run 2026-12-13 on the committed sources:
# "AUDIT theorems=<n> nonstandard=0".
AUDITED = {"lean": 375, "lean-games": 1130}
GAUSS_SEPARATE = 7          # GaussMoments.lean, compiled and audited separately

DECL = re.compile(r"^\s*(@\[[^\]]*\]\s*)*((private|protected|noncomputable|nonrec)\s+)*(theorem|lemma)\s")
BAD = re.compile(r"\b(sorry|admit|native_decide)\b")


def strip_comments(text: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments (doc comments too)."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(text[i]); i += 1
    return "".join(out)


def tree_counts(tree: str):
    files = decls = bad = 0
    for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, tree)):
        dirnames[:] = [d for d in dirnames if d not in (".lake", "build")]
        for f in filenames:
            if not f.endswith(".lean"):
                continue
            files += 1
            code = strip_comments(open(os.path.join(dirpath, f), encoding="utf-8").read())
            decls += sum(1 for line in code.splitlines() if DECL.match(line))
            bad += len(BAD.findall(code))
    return files, decls, bad


def counts():
    return {t: tree_counts(t) for t in ("lean", "lean-games")}


def main():
    for tree, (files, decls, bad) in counts().items():
        print(f"{tree}: {files} files, {decls} theorem/lemma declarations in source, "
              f"{bad} sorry/admit/native_decide outside comments, {AUDITED[tree]} theorems in the axiom audit")
    print(f"lean/CertTowers/GaussMoments.lean: {GAUSS_SEPARATE} theorems, checked separately")
    if any(b for _, _, b in counts().values()):
        sys.exit("sorry, admit or native_decide found")


if __name__ == "__main__":
    main()
