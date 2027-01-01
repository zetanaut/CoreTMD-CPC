# Render the figures

[Home](../README.md) · [Table and theorem index](../guides/paper/README.md) · [S1 and S2](../supplements/README.md)

All eleven numbered figures and six inline diagrams have editable sources. The Python replay checks the numerical drawings without TeX. To render the PDFs, use pdfLaTeX with the Elsevier `elsarticle` class, AMS, mathtools, Latin Modern, graphicx, booktabs, tabularx, microtype, xurl, xcolor, TikZ and hyperref. The [preamble](preamble.tex) and [drawing styles](source/styles.tex) reproduce the article's typography.

```sh
python3 -BS tools/run.py plots
python3 -BS figures/render.py --plots build/rebuilt
```

The first command regenerates `profiles.tex` and `plot.tex` from numerical inputs and compares them with the archived originals. The second writes vector PDFs under `build/figures/`. To typeset from the archived plot sources directly, run `python3 -BS figures/render.py`. The renderer uses a temporary directory and disables shell escape. The standalone drawings omit the manuscript captions.

| Figure | Source | What to follow |
|---|---|---|
| 1 | [Limits and matching](source/limits.tex) | Different QCD relations involving the same proton component |
| 2 | [Joint assignment](source/assignment.tex) | One compatible input for each use |
| 3 | [Multiplicity](source/multiplicity.tex) | A PDF member entering two convolutions |
| 4 | [Transport](source/transport.tex) | A component and the balanced evaluation |
| 5 | [Allowed predictions](source/fit-transport.tex) | [Transferred bounds](../calculations/normalization.json) |
| 6 | [Scheme test](source/scheme-test.tex) | [Converted and copied supports](../expected/scheme.json) |
| 7 | [Agreement](source/agreement.tex) | [Pion branches](../expected/pions.json) |
| 8 | [Kernel](source/kernel.tex) | [Identical predictions and different targets](../calculations/structure.json) |
| 9 | [Fitted profiles](../calculations/profiles.tex) | [Profile generator](../calculations/diagnostics.py) |
| 10 | [Residuals and cuts](../calculations/plot.tex) | [Plot generator](../calculations/figure.py) |
| 11 | [Changing the partner](source/partners.tex) | Compare the recoil and polarized predictions |
| §3.2 | [Operator and image](source/operator-squares.tex) | Check span closure before testing a prescribed map |
| §3.2 | [Image factorization](source/operator-image.tex) | Identify comparisons that act alike on every test |
| §3.2 | [Evaluation on states](source/operator-evaluation.tex) | Identify operator actions that agree on the chosen inputs |
| §3.2 | [Naturality](source/naturality.tex) | Convert and restrict in either order |
| §3.3 | [Input projections](source/projections.tex) | DY uses the distribution block and SIDIS uses both blocks |
| §6 | [From resolved inputs to bins](source/resolution.tex) | Separate ambiguity in the factors from loss under measurement |

Only Figures 9 and 10 are generated from the numerical reports. The other drawings use explicit TikZ coordinates. Editing a numerical input does not redraw those diagrams automatically.
