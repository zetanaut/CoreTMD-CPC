# 1 · Assemble a TMD once

[Guide index](../README.md) · [§§2, 4 and 7.1](../paper/README.md) · [Next → Component records](../records/README.md)

Start with a proton distribution used in both Drell–Yan (DY) production and semi-inclusive deep-inelastic scattering (SIDIS). Its operator definition includes the gauge path, scales, subtraction and tensor conventions. A shared flavor name is insufficient evidence that two calls may read one scalar function.

```sh
python3 -BS -m walkthroughs component
python3 -BS -m coretmd controls
```

## Follow the conversion

In [component.py](../../coretmd/component.py), `Component` carries the hadron, species, projection, path, coordinates, scales and conventions. `MatchedPT` records the caller's premise that the two path orientations are related under the applicable symmetry. `bind` checks the supplied tags. In the example the unpolarized projection returns +1 and the Sivers projection −1. A mismatch in scales or conventions needs separate treatment. The program cannot establish the symmetry premise from equal strings.

## Follow the assembly

Read the [first listing](../../walkthroughs/assemble.py). The joint identifier `fit_7` ties the residual to collinear member `pdf_7` and the other entries in the same assignment. At this one node the [plan](../../coretmd/assembly.py) computes

$$F=U B G=2\times 3\times \tfrac12=3.$$

The value now carries the role `full`. Handing it back to the plan fails the role check. Substituting a residual computed with `pdf_8` fails the collinear check. A real analysis must resolve each short tag against its own stored definitions.

## Follow one assignment across two nodes

Look at `per_node` in the [controls report](../../expected/controls.json). A changed collinear prescription admits candidate 2 at the first node and candidate 1 at the second. The intersection `common` is empty. Choosing the best candidate at each node would splice together a function outside the two supplied assignments.

Use `compatible_residuals` when the new evolution and matching factors are fixed at each node. If they vary with the member, assemble each full assignment under its own plan and keep its identifier through every node.

## Read the remaining controls

| Field | Result | Diagnostic |
|---|---|---|
| `split` | 6 stays 6 for a common split, falls to 3 for one doubled leg and stays 6 if both are doubled | A cancellation can hide a common error. |
| `coefficients` | Strict first-order coefficients 1 and 10, versus 1, 10, 31 and 30 for the untruncated product | Multiplying truncated factors can introduce higher powers. |
| `merged` | 1/5 and 3/20 | Changing the inclusive weights changes a merged multiplicity. |
| `hard` and `measures` | Both hard allocations give 60. Both transverse conventions give the pair (1/2, 4). | Declare where each hard factor and Jacobian enters. |

The forward limit from a GTMD and small-distance matching to a PDF constrain the same component in different ways. These controls assume their input values. They do not compute a GTMD or derive a matching coefficient.
