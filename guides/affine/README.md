# 6 · Verify a common recovery rule or find conflicting inputs

[Guide index](../README.md) · [§6.4, Theorems 12 and 17](../paper/README.md) · [Next → Recoil](../recoil/README.md)

```sh
python3 -BS -m walkthroughs affine
python3 -BS -m coretmd affine examples/affine.json
python3 -BS tools/run.py resolution
```

## From a physical model to five rows

At one resolved radius and fixed scale convention, the manuscript uses three DY products and two SIDIS readings at a common SIDIS scale. The shared proton multipliers are positive. The two pion contractions are $L_0=9F+5U+2S$ and $L_1=13F+5U+2S$. In the reduced model the measured combination is

$$a(y)=\log_4\frac{Y_{01} Z_0}{Y_{00} Z_1}=K-C(d),\qquad C(d)=\log_4(L_1/L_0).$$

For strictly positive F, U and S, Theorem 12 gives the open interval from $a(y)$ to $a(y)+\log_4(13/9)$. The positive reconstruction in the paper is essential here. The solver has no inequality engine.

In [affine.json](../../examples/affine.json), each model fixes the pion ratio through $C(d)=c$. The observation rows are base-four logs of $Y_{00},Y_{01},Y_{11},Z_0,Z_1$ in that order. The columns are the two log proton multipliers, K, the log of $L_0$ and a free splitting coordinate. The last coordinate does not enter these rows. Each model has exactly one offset c in the fifth observation. This c is different from the optional scalar **target offset** `Affine.c`, which defaults to zero.

## Read the certificates

The [solver](../../coretmd/affine.py) represents a prediction as $Bz+b$ and a scalar target as $mz+c$. It solves equality of predictions on two complete real vector spaces. The two constructions can have different numbers of columns. The order, meaning and units of the observation rows must coincide.

| `status` | Inspect | Consequence |
|---|---|---|
| `empty` | A row h with hL = 0 and hd = 1, where L is the horizontal concatenation of the first B and the negative of the second, and d is the second b minus the first | There is no common prediction. This alone says nothing about recovery on either family. |
| `agree` | `dual` and `intercept` | One affine rule on predictions gives the target on both families. |
| `disagree` | `witness`, split at the first parameter dimension | Direct substitution gives equal predictions with unequal targets. |

Compare each model to itself. The recovered row is (−1, 1, 0, 1, −1) in both cases. Their intercepts differ. Comparing the models to one another gives the [log predictions](../../expected/affine.json) (0, 0, 0, 0, 1/6) at K values −1/24 and 0. The two K values refer to admissible constructions of this reduced inverse problem. They do not identify distinct vacuum matrix elements of one fixed operator.

## Check the result independently

```python
import json
from pathlib import Path
from coretmd import Affine, solve_mixed

data = json.loads(Path("examples/affine.json").read_text())
left, right = (Affine(**data[name]) for name in ("left", "right"))
result = solve_mixed(left, right)
assert result.verify(left, right) and result.status == "disagree"
cut = len(left.m)
y, k = left.evaluate(result.witness[:cut])
other_y, other_k = right.evaluate(result.witness[cut:])
assert y == other_y and k != other_k
print(k, other_k)
```

For nonempty intersections the complete solution is `origin + (I − G L)t` for arbitrary t. The certificate checks the origin and `L G L = L`. See the [test cases](../../tests/test_affine.py) for redundant rows, disjoint images and non-unique targets. Use rational strings for exact coefficients. The framework needs a separate justification for passing to unconstrained log coordinates.

## Design a new observation

In [resolution.json](../../calculations/resolution.json), the target is $q=4^K$. The two families each identify q separately. For the finite design the pooled error is 1/24. Adding the proposed scale measurement or negative-charge rows resolves these particular families. The charge example depends on the pion amplitudes. Inspect `charge_degeneracy` for the exception. The 1/24 here is a radius in q on a grid. The −1/24 above is a signed difference in K at a particular witness.
