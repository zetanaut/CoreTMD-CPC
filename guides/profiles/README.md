# What the fitted shapes allow

[Home](../../README.md) · [Paper guide](../paper/README.md) · [Input files and sources](../../DATA.md)

Run the three Section 5 comparisons without downloading a fit.

```sh
python3 -BS -m coretmd profile
```

The [reference report](../../expected/profile.json) gives errors as fractions. All tests evaluate specified members with their other inputs held fixed. They compare functions before summing flavors or integrating bins.

## Can one profile reproduce two flavors?

At x = 0.1 each ART23 inverse length is 0.9 λ₁ + 0.1 λ₂. Take the hyperbolic secant of the inverse length times the radius. The best common profile is the harmonic mean of the two positive values. Its worst relative error is the absolute difference divided by their sum.

| Sample | Mean parameter row | Median member error | Members above 10% |
|---|---:|---:|---:|
| MSHT20 | 24.9% | 24.4% | 952 / 1,000 |
| NNPDF3.1 | 0.84% | 20.8% | 241 / 300 |

These comparisons use b = 1 GeV⁻¹. In the MSHT20 mean row, replacing only the down second endpoint with the up value takes the error to 3.9%. For NNPDF3.1, the up profile exceeds the down profile in 140 members and the reverse holds in 160. The two contributions to the mean difference nearly cancel. A nonlinear calculation on mean parameters need not describe a typical member.

A fit with a shared profile can change the other inputs. The counts alone say nothing about the statistical preference of the data for either family.

## Can a new profile absorb a kernel shift?

Field 5 is 1 for all 1,000 MSHT20 members. At the precision of the file, 45 members have B_NP = 1.48081. Requiring a common PDF identifier as well leaves the pairs 288–289 and 517–518, with identifiers 289 and 505 respectively. These are the two entries in `free_normalization`. At b = 4 GeV⁻¹ each pair supplies three required values for an ordered up-quark term. Equation (27) uses log concavity to place a lower bound on any trial profile in this family, even after freeing the normalization.

```python
from coretmd.profiles import ordered_terms, shape_bound

for pair in ordered_terms():
    h = pair["required"]
    print(pair["first"], pair["second"], shape_bound(h))
    assert abs(shape_bound([7*x for x in h]) - shape_bound(h)) < 1e-12
```

The lower bounds are 0.31% and 1.27%, rounded down. Fixing the second member’s shape and optimizing only the common scale gives 9.0% and 22.4%. A zero lower bound would leave the question open.

For comparison, a separate three-node exercise fixes the normalization and uses illustrative inputs. Run `python3 -BS -c "from coretmd.diagnostics import profile_test; print(profile_test()['minimax'])"` to see its result. It does not enter the published-member comparison.

## Why can a contrast have zero variance?

For each MAP22 member one coefficient multiplies b². Evaluate the same curve at 2.1, 2.5 and 2.9 GeV⁻¹. Subtract 0.54 times the first and 0.46 times the third from the middle value. The result is zero, since the weights interpolate b² exactly. Combining the three marginal variances as if independent gives a standard deviation of 0.0162 instead. A parameter that changes the shape need not obey this identity.

See the [calculations](../../coretmd/profiles.py) and [numerical tests](../../tests/test_profiles.py).
