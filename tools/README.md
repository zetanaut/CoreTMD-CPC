# Repository tools

[Home](../README.md) · [Tests](../tests/README.md) · [Paper index](../guides/paper/README.md)

## Check the calculations

Use the first command to check the files, examples and E605 bin selection. Add `--full` to reproduce the numerical results in [S2](../calculations/README.md).

```sh
python3 -BS tools/check.py
python3 -BS tools/check.py --full
```

## Run one paper calculation

Run `python3 -BS tools/run.py pairing` from the top directory to test the proposed conversions. Replace `pairing` with any of the names below to run another calculation.

| Argument to `python3 -BS tools/run.py` | Program | Reference |
|---|---|---|
| `kinematics` | [SIDIS scale alignment](../calculations/kinematics.py) | [JSON](../calculations/kinematics.json) |
| `pairing` | [Affine pairing screen](../calculations/pairing.py) | [JSON](../calculations/pairing.json) |
| `products` | [Ordered products](../calculations/products.py) | [JSON](../calculations/products.json) |
| `normalization` | [Family transport](../calculations/normalization.py) | [JSON](../calculations/normalization.json) |
| `structure` | [Joint inputs, recovery and appendices](../calculations/structure.py) | [JSON](../calculations/structure.json) |
| `resolution` | [Observation plans](../calculations/resolution.py) | [JSON](../calculations/resolution.json) · [timings](../calculations/timings.json) |
| `accepted` | [Acceptance intervals](../calculations/accepted.py) | [JSON](../calculations/accepted.json) |
| `diagnostics` | [Profiles and ranks](../calculations/diagnostics.py) with [additional witnesses](../calculations/stress.py) | [JSON](../calculations/diagnostics.json) |
| `regularity` | [Refit replay](../calculations/regularity.py) | [JSON](../calculations/regularity.json) |
| `plots` | [Profile generator](../calculations/diagnostics.py) and [recoil generator](../calculations/figure.py) | [Figure 9](../calculations/profiles.tex) · [Figure 10](../calculations/plot.tex) |

For Table 8 append `--time` to `resolution`. The `plots` command writes two files under `build/rebuilt/` and checks their contents against the supplied sources. Full replay also regenerates the diagnostics used for the profile drawing. See [all figures](../figures/README.md).

## Read and export the supplement webpages

The [overview](../supplements/index.html), [S1](../supplements/s1.html) and [S2](../supplements/s2.html) are static HTML. Open them directly in a modern browser with native MathML support. They use relative links and local CSS. JavaScript adds section highlighting and copy buttons. Equations, tables, shell commands and downloads remain available without it.

```sh
python3 -BS tools/pages.py --verify
python3 -BS tools/pages.py --export build/supplement-site
```

The first command tests the links and the examples on the pages. The second saves the pages and their downloads in a new directory. Open `build/supplement-site/index.html` in a browser.

To rebuild the pages from the S1 LaTeX, the S2 instructions and the Table 6 data, use [pages.py](pages.py) with Pandoc 3.9.

```sh
python3 -BS tools/pages.py --build
python3 -BS tools/pages.py --check
```

The second command compares the generated pages with the supplied HTML.
