# The Core TMD and the Typed TMD

## Reproducible calculations

Run this command in the directory containing `reproduce.py`. All examples work offline with Python 3.9 or later and the standard library.

```sh
python3 -BS reproduce.py
```

The program runs the tests, compares the results with the supplied values and regenerates the sources for Figures 9 and 10. It repeats the recoil calculation on three grids. Look for `All checks passed.` at the end.

## Recoil calculations

[Supplement S1](recoil_checks.pdf) follows the E605 example. Sections 1 and 2 compare the fraction below a recoil cut with the fraction conditional on recoil below 1.6 GeV. Sections 3 and 4 examine which profiles a network can represent and bound the score for a common knot profile. Section 5 compares the cost of a common fit with the largest cost along a path between the two assignments. The program `regularity.py` checks the path bounds with rational arithmetic after quadrature.

## Inspect or change a calculation

To explore one result, run the first two lines below in a POSIX shell to unpack the software and set the import path. Then run the calculation of interest. The extracted package includes a Python reference, sample inputs and expected results.

```sh
python3 -m zipfile -e CoreTMD-0.4.0rc2.zip .
export PYTHONPATH="$PWD/CoreTMD-0.4.0rc2"
python3 -BS -m coretmd affine CoreTMD-0.4.0rc2/examples/affine.json
python3 -BS products.py
python3 -BS regularity.py
python3 -BS pairing.py
python3 -BS normalization.py
python3 -BS structure.py
python3 -BS resolution.py --time
python3 -BS accepted.py
python3 -BS diagnostics.py
mkdir -p rebuilt
python3 -BS diagnostics.py --figure < diagnostics.json > rebuilt/profiles.tex
python3 -BS -m coretmd recoil | python3 -BS figure.py > rebuilt/plot.tex
cmp rebuilt/profiles.tex profiles.tex
cmp rebuilt/plot.tex plot.tex
```

The programs print their results as JSON. If the spin calculation finds equal favored and disfavored amplitudes, it reports which combination of transversities the data leave undetermined.

The last five commands regenerate the two drawings in `rebuilt/` and compare them with the supplied TeX files. A successful `cmp` prints nothing.

| Input | Reproduced result |
|---|---|
| `coretmd affine` | Section 6.4 and Theorem 17. Fixed-ratio log predictions and unequal kernels. The package tests also recover the contrast from a single family and check empty overlaps. |
| `products.py` | Section 3.7. Ordered versus summed inputs, missing products, coefficient changes, disconnected graphs and joint signs. |
| `regularity.py` | Table 6. Recompute all separate and common scores on the default grid from stored mixtures. Verify the two degree-six path bounds with rational arithmetic after quadrature. |
| `pairing.py` | Theorem 2 and Section 7.1. Exact affine conversion test. `screen` accepts integer and rational entries. The function `run` constructs eight tables and tests seven proposals, including an interchange of two momentum fractions. Two further tests use two flavors, three radii and unequal fraction grids, with one deliberately wrong sign in the second test. |
| `normalization.py` | Figure 5. Transport the full pion and proton values, then repeat the check with copied limits and with an unconverted partner. |
| `structure.py` | Tests of joint inputs, component records, common affine extensions and the evolution comparisons. The examples include 216 rational shifts and 405 evolution comparisons. |
| `resolution.py` | Positive reconstruction and exceptional charge pair in Section 6.4, three measurement plans and Table 8. The default runs correctness tests. The optional timing mode adds 11 timed calls to `compare` per size and plan, after a warm-up, with the tables already built. |
| `accepted.py` | Table 5. Compute the accepted intervals on the profile path at three resolutions. In `unconditional`, compare the closest interval endpoints with the minimum gap at matched spectra. The `nearby` values give the weighted distance, conditional gap and lower bound at slope 0.01. |
| `diagnostics.py` | Figure 9 and Table 5. The `pp` rows give the probabilities below 1 and 1.6 GeV and their ratio. The report also includes derivative ranks, singular values and the effect of changing the assumed errors. The `paths` results come from `stress.py`. |
| `figure.py` | Figure 10. Use the recoil report and `diagnostics.json` to draw the residuals and the gaps between assignments. |
| `*.json` | Reference results for the eight scripts. `timings.json` additionally records the measured times for Table 8. |

In `pooled_bound` in `stress.py`, the local variables `t`, `p`, `B` and `y` correspond to the scaled data, reference prediction z, matrix J and auxiliary vector ρ in S1 §4, respectively.

The recoil calculation uses floating-point arithmetic for the radial integration and network activation. After rationalization, it compares the two finite contractions exactly. The timing measurements used an Apple M3 with CPython 3.9.23. The tests compare numerical results independently of run time.

The numerical comparisons use these tolerances.

* Path coefficients and intervals use a relative tolerance of 1e-8 and an absolute floor of 1e-11.
* Floating-point diagnostics use the same relative tolerance and an absolute floor of 1e-12.
* The three sensitivity coefficients use a relative tolerance of 1e-7. The tolerance for transported endpoints is 1e-12.
* The maximum discrepancy in the evolution check must stay below 1e-8. The paper reports the observed discrepancy separately.

The 64 E605 bins come from G. Moreno et al., [HEPData, version 1, Tables 17–21](https://doi.org/10.17182/hepdata.22831.v1). The calculation keeps the supplied longitudinal coefficients and trained shapes fixed. Only the mass normalizations are fitted again when varying the error weights. For the bin selection, units and model assumptions, see `DATA.md` in the extracted software.

## Repeat the optional optimization

With the same PYTHONPATH as above, use a Python environment with NumPy and SciPy. The reference calculation used CPython 3.9.23, NumPy 1.26.3 and SciPy 1.13.0.

```sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B refit.py > new-fits.json
```

Compare with `refits.json`. Each grid (40, 80 or 160 subdivisions) has seven shape families. For each family the two-profile and common-profile fits separately use 24 Dirichlet starts, seed 50, SLSQP with analytic gradients and profiled mass normalizations. Successful starts, scores and retained mixtures are recorded. Only the best attained values are reported. Libraries and machines may change the selected minimum, especially for nearly tied solutions. This does not retrain the archived neural networks. To check new mixtures, use a separate copy of the directory, replace its `refits.json` with the new output and run `python3 -BS regularity.py` there.
