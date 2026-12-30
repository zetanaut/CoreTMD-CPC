# Rebuild the inputs to the recoil calculation

[Home](../README.md) · [Data provenance](../DATA.md) · [E605 walkthrough](../guides/recoil/README.md)

The E605 example uses [64 bins](../coretmd/data/e605_bins.csv) and [two rows of network parameters](../coretmd/data/n1_weights.csv). Here you can repeat the bin selection, compute the longitudinal coefficients and train the two models independently.

## 1. Inspect the data selection

```sh
python3 -BS origins/bins.py
```

[e605.csv](e605.csv) transcribes the 74 measurements and statistical errors from [HEPData ins302822 v1, Tables 17–21](https://doi.org/10.17182/hepdata.22831.v1), corresponding to [Moreno et al.](https://doi.org/10.1103/PhysRevD.43.2815). The columns are table number, mass edges and recoil center in GeV, invariant yield per nucleon and statistical error in pb/GeV². The 0.2 GeV bin width is the analysis prescription. [bins.py](bins.py) checks centers, applies the upper-edge cut and adds 5% in quadrature to the statistical error. It verifies the first five columns of the selected table. This step uses the standard library.

## 2. Recompute the sixth column

This optional step needs NumPy and a local copy of the central `NNPDF40_nnlo_as_01180_0000.dat` member in LHAPDF grid format. [DATA.md](../DATA.md) identifies the source, quadrature, energy approximation and conversion factors. The script checks that you have the correct grid before [interpolation](grid.py). To run in a POSIX shell, set `PDF_GRID` to the path of that member, then run from the repository root.

```sh
mkdir -p build
python3 -B origins/bins.py --grid "$PDF_GRID" --output build/e605-rebuilt.csv
```

This implements the stated five-flavor, tree-level prescription. It checks every longitudinal coefficient against the reference at relative tolerance 1e−10 and creates a fresh table. In the reference environment all six columns reproduced the archived file byte for byte. Passing is conditional on that grid and prescription.

## 3. Check or retrain the networks

The first command requires NumPy. The second also needs SciPy and a fresh output path.

```sh
python3 -B origins/networks.py
mkdir -p build
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B origins/networks.py --train build/new-weights.csv
```

[networks.py](networks.py) reconstructs the radial projection, checks the stored scores, and optionally trains separate and common networks from nine starts each. For the common network the transverse block is duplicated when writing the two-row file. This training uses the 64 supplied bins. It differs from the seven shape refits of [Table 6](../calculations/refit.py).

Using Python 3.9.23, NumPy 1.26.3 and SciPy 1.13.0, the separate and common objectives were 38.70520893 and 58.85645284. One entry out of 110 differed by about 2.8 × 10⁻¹⁷ on retraining. Optimizers and arithmetic can produce different parameters. Use the archived rows for the paper's exact finite tests. The scripts refuse to overwrite an existing output file.
