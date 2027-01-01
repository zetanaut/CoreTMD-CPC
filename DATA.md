# Numerical inputs and sources

The MIT license covers the original CoreTMD software. The experimental data and external fit inputs retain their own terms. Please cite the original analyses below when using their results.

## Published parameter comparisons

The [ART23 analysis](https://doi.org/10.1007/JHEP05(2024)036) by Moos, Scimemi, Vladimirov and Zurita supplies the residual and evolution formulas. The two sources are [ART23_MSHT20.rep and ART23_NNPDF.rep](https://github.com/VladimirovAlexey/artemide-public/tree/3dabbdeaae2904e390861ffb3e312152cda4012e/Models/ART23/Replica-files). Field numbers below start at one. Row 0 is the mean parameter vector. Use members 1–1000 and 1–300 respectively for sample statistics.

- `coretmd/data/art_nodes.csv` contains the inverse lengths in GeV at x = 0.1, computed as 0.9 times the first endpoint plus 0.1 times the second. Fields 6–7 give the up pair and 8–9 the down pair.
- `art_means.csv` gives the four endpoints of each row 0 for the sensitivity check.
- `art_pairs.csv` retains the two pairs of positive MSHT20 members with identical PDF index, B_NP and perturbative scale multiplier (fields 18, 2 and 5 at file precision). Field 5 is 1 for all 1,000 MSHT20 members. At the precision of the file, 45 members have B_NP = 1.48081. Requiring a common PDF identifier as well leaves the pairs 288–289 and 517–518, with identifiers 289 and 505 respectively. The table gives B_NP, second-minus-first differences of fields 3–4 and the up endpoints for each member. The equality of the three identifiers is the selection rule. It implies no equality of measured yields.

For the [MAP22 analysis](https://doi.org/10.1007/JHEP10(2022)127) by Bacchetta et al., read the first value of each vector under Parameters in [MAP22_N3LL](https://github.com/MapCollaboration/NangaParbat-Legacy/blob/340fd2f6db262560adacbcaf10ea475e6922d73b/FitResults/MAP22_N3LL/Report/Parameters.yaml). The table `map_curves.csv` stores the resulting coefficients −g₂²/2 in GeV² for the 250 members. Each coefficient is used at all three radii. The separate central fit is excluded.

The four tables are sufficient for these diagnostics only. To regenerate them from the original sources, run `python3 -BS calculations/prepare_profiles.py --output fresh` from the repository root. Add `--directory PATH` to read local copies of the three files. The script verifies the version of each input before extracting values. In the S2 folder the script sits next to `reproduce.py`. Cite the original analyses when using their results.

## E605 recoil example

The E605 example tests whether two assignments of transverse profiles give the same predictions in the measured bins. The calculation uses stored longitudinal coefficients, network parameters and normalizations. You can repeat it without fitting a new distribution.

## Input tables

* `coretmd/data/e605_bins.csv` has 64 rows in mass-major order. Fields are zero-based mass and recoil indices, recoil center in GeV, per-nucleon invariant yield, effective standard deviation and fixed longitudinal coefficient S_i. The last three use pb/GeV². Source measurements are [Moreno et al., Phys. Rev. D 43, 2815 (1991)](https://doi.org/10.1103/PhysRevD.43.2815), [HEPData ins302822 v1, Tables 17–21](https://www.hepdata.net/record/ins302822?version=1). Values and statistical errors follow HEPData. The 0.2 GeV bin width is documented in [Moreno López, thesis, p. 73](https://lss.fnal.gov/archive/thesis/1900/fermilab-thesis-1989-14.pdf#page=82).
* The five mass intervals in GeV are 7–8, 8–9, 10.5–11.5, 11.5–13.5 and 13.5–18. From 74 points retain bins with upper edge at most 0.2 times the interval midpoint plus 0.5 GeV. This gives 10, 11, 13, 15 and 15 rows. Use the quoted statistical uncertainty in quadrature with 5% of each yield. A floating normalization per mass interval absorbs an overall scale. The quoted 15% common uncertainty is not added separately. These choices define a diagnostic objective, without a covariance model.
* `coretmd/data/n1_weights.csv` has two headerless rows. The first row supplies A and B. The second supplies the separate fit T with its shared block duplicated. T has its own five fitted normalizations. In each row the first five entries are mass normalizations. Entries 6–30 are the first profile and 31–55 the second. Each block lists eight input weights, eight hidden biases, eight output weights and one output bias. Inputs to the network are numerical radii in GeV. Knot values before normalization use softplus of the tanh network output clipped below at −50. Profiles normalized under 2πr dr carry GeV⁻². The exchange changes which block is assigned to each hadron. Both the role and the common assignment identifier are checked before evaluation.

## Origin of the fixed factors

The stored S_i supply the input to the calculation and are model coefficients. They include the following approximation to the energy conversion. For s = (38.8 GeV)² take three-point Gauss–Legendre integration in mass M and in x_F between −0.1 and 0.2. Average only over x_F. Write x₁,₂ = (√(x_F²+4M²/s) ± x_F)/2. In each bin, integrate

```text
[4π α²/(9 M² s)] [2M/(x₁+x₂)] [2E/(π√s)]
× Σ_q e_q² [f_q/p(x₁,M) f_qbar/Cu(x₂,M) + f_qbar/p(x₁,M) f_q/Cu(x₂,M)]
```

over the specified rule. Multiply by 0.3894 × 10⁹ for conversion to pb and divide by the bin width in q_T². Use α = 1/137.036 and E = √(M² + q_center² + (0.05√s)²). The latter evaluates the conversion at x_F = 0.1 and the bin center. Five quark flavors enter at tree level. For copper take the isospin mixture with proton fraction 29/63.546, interchanging u and d in the neutron. Nuclear PDF changes and transverse evolution are omitted.

The coefficients were computed with the central [NNPDF4.0](https://arxiv.org/abs/2109.02653) member `NNPDF40_nnlo_as_01180_0000.dat` in [LHAPDF format](https://arxiv.org/abs/1412.7420), using a local cubic interpolator. The supplied table already includes these coefficients, so you can run the example without the grid.

## How the profiles were fitted

The Gaussian width is the printed value 1.94665 GeV² from a scan and minimization on [0.15,6] GeV² with mass normalizations profiled by weighted least squares. For this replay compute those normalizations again at the supplied width. Change the proton share to 1/3 and 1/2. The original spectrum depends only on the sum of widths.

The supplied networks were selected by weighted least squares on these 64 rows. The initialization used Gaussian widths (0.8,1.2), (1,1) and (0.5,1.5) GeV² with seeds 0, 1 and 2, approximated at the knots. Mass normalizations started at 1.6. SciPy bounded least squares used nonnegative normalizations and unrestricted weights, up to 150 function evaluations per start and 1500 from the best result. A new fit can return different profiles. The package tests the supplied solutions and does not perform that optimization.

## Numerical checks and performance

```sh
python3 -BS -m coretmd recoil --subdivisions 80
python3 -BS -m coretmd recoil --subdivisions 160
python3 -BS -m timeit -r 11 -n 1 -s "from coretmd.recoil import replay" "replay()"
```

The default uses 40 subdivisions per 0.4 GeV segment. On the default grid the Gaussian and neural objectives are 86.05886 and 38.70521 for the independently fitted profiles. The tied objective is 58.85645 and its conditional fraction R at 1 GeV is 0.56238. P(q) is the probability of recoil below q. R(q) divides P(q) by P(1.6 GeV) for the same assignment. At 0.8 GeV the neural gap is 0.037670 for P and 0.080019 for R. The two finer spacings give 0.037637 and 0.037629 for P, and 0.079995 and 0.079991 for R. The preferred cuts in the tested menu stay fixed. Refined grids generally change the objective at fixed weights. Only the radial projection is varied. Recompute each shape's normalization at each resolution. The three grids test numerical sensitivity of this example and provide no experimental uncertainties.

For the timing reported in the article use the median of the 11 calls. The timeit command prints the best. To obtain all three summaries run

```python
import statistics, timeit
x = timeit.repeat("replay()", "from coretmd.recoil import replay", number=1, repeat=11)
print(min(x), statistics.median(x), max(x))
```
