# 7 · Reproduce the E605 diagnostic

[Guide index](../README.md) · [§6.6 and Appendix E](../paper/README.md) · [S1 and S2](../../supplements/README.md)

This reduced tree-level example separates a symmetry of a calculation from a conclusion about hadrons. The 64 observations are proton–copper bins. The proposed proton–proton quantities are model recoil diagnostics. They omit parton luminosities and acceptance.

## Start with the two target definitions

```sh
python3 -BS -m walkthroughs recoil
python3 -BS -m coretmd recoil
```

The first command evaluates the stored profiles and reads the Table 6 reference results. The second writes the [full report](../../expected/recoil.json). At a cut of 1 GeV, P is unconditional and R divides it by the probability below 1.6 GeV.

| Stored assignment | P(1) | P(1.6) | R(1) |
|---|---:|---:|---:|
| A | 0.39137 | 0.68227 | 0.57364 |
| B | 0.38975 | 0.72827 | 0.53517 |
| T | 0.39880 | 0.70913 | 0.56238 |

A and B exchange the two profiles. Their symmetric proton–copper convolutions coincide. The difference is about 0.16 percentage points for P(1), 4.60 for P(1.6) and 3.85 for R(1). The denominator matters. T is a separately fitted common profile.

## Check how much the model family matters

```sh
python3 -BS tools/run.py accepted
python3 -BS tools/run.py diagnostics
python3 -BS tools/run.py regularity
```

| Calculation | Where to look | Interpretation |
|---|---|---|
| [Accepted path](../../calculations/accepted.json) | `ranges`, `unconditional`, `hundredth_grid`, `nearby` | Compare the discrete sample, continuous branch intervals and differences at equal responses. Each grid uses its own base score. |
| [Derivative and error tests](../../calculations/diagnostics.json) | `grids`, `weights`, `shared` | A local rank at the stored profiles does not exclude a distant exchange. The 5% term is a proxy error. |
| [Additional witnesses and bounds](../../calculations/stress.py) | `paths` in the diagnostics report | Additional network pairs can reverse the signed gaps. The bounds in S1 §4 use the same finite operator and weights. |
| [Shape restrictions](../../calculations/regularity.json) | `difference`, `gap_P`, `gap_R`, `path_excess_bound` | Each comparison uses its own separate fit and five optimized mass factors. Multiply fractional gaps by 100 for percentage points. |

For Section 7.3 run `python3 -BS tools/run.py accepted` and inspect `gaussian` in the first grid. The `nearby` pair (0 and 0.99) and the `endpoints` pair (0 and 1) give `lower_bound_R` of 0.01480556 and 0.01923386. Each value is half the R(1) gap times the Gaussian overlap. These use the hypothetical common diagonal covariance. The separate top-level `nearby` array uses a slope limit.

Table 4 uses the stored network weights. Table 6 fits free knot heights afresh in its first row. The two pairs can have similar costs and different target gaps. With cubic tapers and tapered exponentials the common fit costs about 2.04 and 0.71 additional units, respectively. Both absolute scores are worse than the free-knot scores. In these two families the path through a common fit stays within four units of its own attained separate fit. The allowance has no confidence-level interpretation. The result does not establish different transverse motion in the two hadrons.

## Optional optimization

The archive replays predictions from supplied coefficients and weights. It also supplies the [refit program](../../calculations/refit.py) and [reference mixtures](../../calculations/refits.json) for seven shape families. In a POSIX shell with NumPy and SciPy available, run from the repository root.

```sh
mkdir -p build
PYTHONPATH="$PWD" OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B calculations/refit.py > build/new-fits.json
```

The reference environment used Python 3.9.23, NumPy 1.26.3 and SciPy 1.13.0. Three grids × seven families × two fit choices × 24 starts gives 1,008 starts. Check convergence counts, retained scores and mixtures. Other environments may choose different minima. Follow [S2](../../calculations/README.md) to test new mixtures in a scratch copy. This step does not train the archived networks or regenerate the longitudinal coefficients. For those distinct operations use [Input reconstruction](../../origins/README.md). The archived inputs are documented in [DATA.md](../../DATA.md).
