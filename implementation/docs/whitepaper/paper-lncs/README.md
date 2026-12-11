# ML-DSA Lattice Aggregator — Research Paper (LNCS / IACR ePrint format)

Publication-grade LaTeX source for the paper
*"Aggregating a Post-Quantum Validator Quorum into a Single Standard
ML-DSA-65 Signature."*

## Files

- `paper.tex` — main source (Springer LNCS `llncs` class).
- `refs.bib`  — bibliography (BibTeX, `splncs04` style).
- `paper.pdf` — compiled output (17 pages).

## Build

Requires a TeX Live installation with the LNCS class and standard packages
(`llncs`, `amsmath`, `tikz`, `algorithm2e`, `listings`, `booktabs`,
`tabularx`, `microtype`, `lmodern`, `cleveref`, `hyperref`).

```sh
latexmk -pdf paper.tex        # runs pdflatex + bibtex automatically
# or, manually:
pdflatex paper && bibtex paper && pdflatex paper && pdflatex paper
```

On Debian/Ubuntu the class and style ship in:
`texlive-latex-recommended texlive-publishers texlive-science
texlive-latex-extra texlive-fonts-recommended lmodern`.

## Notes

- The paper reformats and elevates the v0.2.0 technical whitepaper into a
  standard academic construction-paper structure matching the comparable
  threshold-lattice literature (Threshold Raccoon, Ringtail, Trilithium,
  Quorus, Threshold Signatures Reloaded).
- All figures are native TikZ (no external images); equations are LaTeX.
- The security result (Theorem 1) is stated under an explicit, named set of
  assumptions (A1–A9) and expressed as the Epsilon Residual Ledger advantage
  decomposition. The three foundational lemmas (transcript injectivity,
  subthreshold privacy, conditional aggregation correctness) are proved
  unconditionally.

## Machine-checked core

The three foundational lemmas (`lem:injective`, `lem:privacy`, `lem:correct`), obstructions
(O1)/(O2) and the rejection count `eq:rej1` are formalized in Lean 4 in
[`formal/lean/`](../../../formal/lean/README.md), including findings where the paper or the code
needed an extra hypothesis. `thm:main` is a target and is not formalized.
