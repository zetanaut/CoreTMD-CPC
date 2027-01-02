# 5 · Distinguish identification from selection

[Guide index](../README.md) · [Theorem 13, Proposition 14 and Table 3](../paper/README.md) · [Next → Affine certificates](../affine/README.md)

```sh
python3 -BS -m walkthroughs inference
python3 -BS -m coretmd pions examples/pions.json
python3 -BS -m coretmd spin examples/spin.json
python3 -BS -m coretmd study examples/partners.json
```

## One prediction, two targets

In the [inference example](../../walkthroughs/inference.py) the two assignments give the same pair yield B = 27.7 and negative-pion targets N = 20.2 and 21.8. A rule using only B must assign one answer. The best midpoint for these two values is 21. At least one error is at least 0.8.

Inspect `out["pair"]` for the witnesses. The sample returns `lower_bound = 4/5` and `minimum_error = None`. If the two rows define the entire problem, the same number becomes the exact minimax error. Adding a family name to the observation would instead give the estimator extra information.

Change the second pair to (27.175, 21.4). Equality no longer gives a collision. If a rule may change by at most one unit of N per unit of B, the two predictions can absorb only 0.525 of a 1.2 target difference. Half of the remaining discrepancy is 0.3375. In [compare](../../coretmd/reuse.py), the metric and slope are scientific choices. A chain of close predictions does not define an exact equivalence.

## Polarized example

The [spin input](../../examples/spin.json) fixes one reduced node with two light flavors in fragmentation, valence-only transversity and the stated charge and isospin assumptions. [The solver](../../coretmd/spin.py) recovers all four nonsingular real branches of the response (26, −19, 13, −12) and checks them by substitution. Look at the [reported identifiers](../../expected/spin.json).

| Additional assumption | Branches | Minimum worst-case error for u |
|---|---|---:|
| None | ++, +−, −+, −− | 2 |
| u positive | ++, −+ | 7/8 |
| Magnitude of d at most 2 | ++, −− | 2 |
| Both | ++ | 0 |

The magnitude cut is a prior in this example. A unique value after both restrictions need not follow from the measurements. Setting `fav` and `dis` both to 1 in a copy produces a singular channel. The program identifies the free combination instead of assigning it a value.

## Add information while holding the family fixed

The [partner study](../../expected/study.json) compares four joint inputs. Inspect `original.union.lookup` and `augmented.union.lookup`. Appending the idealized partner value D² takes the minimum error for F from 1 to 0 on that declared finite domain. Removing both coverage statements in a copy preserves the counterexample in the original plan and leaves the augmented claim unresolved.

`Region` filters the **reported range** of the target on a selected set of readings. The lookup still tests the full supplied family. To change the family, filter its cases explicitly and reassess coverage.
