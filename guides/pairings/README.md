# 3 · Test conversions and a missing reaction

[Guide index](../README.md) · [§§3.3, 3.6–3.7 and 7.1](../paper/README.md) · [Next → Transport](../transport/README.md)

Run the short example and then inspect the three full reports.

```sh
python3 -BS -m walkthroughs pairings
python3 -BS tools/run.py pairing
python3 -BS tools/run.py products
python3 -BS tools/run.py structure
```

## Independent tables

At a fixed radius and flavor, Theorem 5 preserves the independent unpolarized pairings with fixed nonzero weights by reciprocal changes. Under the diagram's assumptions the four factors transform as follows.

| Factor | Distribution q | Distribution antiquark | Fragmentation q | Fragmentation antiquark |
|---|---:|---:|---:|---:|
| Multiplier | u | 1/u | 1/u | u |

The multiplier is nonzero and shared across fractions and the relevant tags. Both SIDIS products, the DY product and the corresponding annihilation product are invariant. With the stated charge-conjugation compatibility, u² = 1. Requiring more maps to commute can shrink the allowed symmetry even before fitting another datum.

[screen](../../calculations/pairing.py) accepts rational affine proposals indexed by `(kind, species, tag)`. Each matrix has an extra final column for offsets. Rows are radius-major. A nonzero offset, a swapped fraction or an isolated rescaling fails for different reasons. [See the returned rows and columns](../../calculations/pairing.json). Passing this test alone does not authorize a QCD scheme change.

## Balance and ordered products

A balanced evaluation identifies the two ways to pass an allowed action across a paired input. Proposition 7 makes a calculation that respects those identifications factor through the quotient. In the independent **positive ordered** graph one can compute the missing product by cancellation. With unit coefficients,

$$D_{\bar q}D_q=\frac{(F_qD_q)(F_{\bar q}D_{\bar q})}{F_qF_{\bar q}}=\frac{6\times35}{10}=21.$$

[missing](../../calculations/products.py) removes known coefficients, propagates values through the graph and checks consistency on revisits. Remove the DY edge and the two assignments in [disconnected](../../calculations/products.json) give 1 and 2. A known zero, a missing edge and a measured flavor sum cannot be freely substituted for one another.

## Two blocks and complete sums

Theorem 8 drops the separate species projections. Write the sums as $Y=F^{\mathsf T}VF$ and $S=F^{\mathsf T}WD$. With independent unrestricted real blocks and fixed output coordinates, the symmetry is now $F\mapsto MF$, $D\mapsto W^{-1}M^{-\mathsf T}WD$ with $M^{\mathsf T}VM=V$. A species interchange can become allowed. The independent-table screen does not implement this broader classification.

For the aligned annihilation weights $C=\lambda W^{\mathsf T}V^{-1}W$, Theorem 9 requires full **species** rank of Y for recovery of the whole annihilation matrix. Solve $YX=S$ and compute $Y_{\rm ann}=\lambda S^{\mathsf T}X$. In the [summed calculation](../../calculations/structure.json) the third row of Y is the sum of the first two. The first two rows are independent, so this singular 3 × 3 matrix has rank two, enough for the two species. [summed_channels](../../calculations/structure.py) obtains $Y_{\rm ann}$ with rows (6,8) and (8,8) and checks it against direct evaluation.

The hypotheses concern complete matrix entries at one resolved radius. A few binned cross sections need a separate analysis.

## Check the scales before combining reactions

Run `python3 -BS tools/run.py kinematics`. At leading power with a common quark kernel the alignment condition fixes SIDIS inelasticity to $y=\sqrt{s_{\rm DY}}Q_A/s_{\ell N}$. For 38.8 GeV and 10.58 GeV, the product is about 411 GeV². The fixed-target examples require y above one. At [electron–proton energies](https://eic.jlab.org/Parameters/index.html) of 28.6 and 140.7 GeV the values are about 0.50 and 0.021. At x = 0.1 both give a SIDIS scale of 6.4 GeV.

This is an energy check. Using the E605 collision energy does not turn proton–copper data into a common-hadron matrix. Acceptance, common weights, resolution and rank still need separate checks. To try another energy, use [coverage](../../calculations/kinematics.py).
