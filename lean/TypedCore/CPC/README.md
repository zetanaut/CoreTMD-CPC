# A guide to the proofs

The table follows the article numbering. Definitions 1 and 10 introduce objects. The remaining 22 entries are mathematical results. Several results are proved in steps, with an alternative choice of coordinates where indicated. For the two computer-assisted results, read the limits below before using the certificates.

| Result | Lean source | What to look for |
|---|---|---|
| Theorem 2 · Operator representation | [Operator](Operator.lean), [Recovery](Recovery.lean) | `K` is the image of pullback on the chosen insertion. `factor`, `image_unique` and `least` give descent, uniqueness of the image and minimality. `classify` and `induce` prove the two unique correspondences between natural actions and realized linear restrictions. `test_map` checks a prescribed test action. `compose` checks pullback order. |
| Corollary 3 · Coupled components | [Operator](Operator.lean) | `smallest_block` proves inclusion, stability and minimality of the sum over all comparisons. |
| Proposition 4 · Evaluation | [States](States.lean) | `evaluation`, `evaluation_quotient`, `lift_comp` and `evaluation_square` give the induced action, surjection, point separation and naturality. |
| Theorem 5 · Separate tables | [Pairings](Pairings.lean), [Operator](Operator.lean), [finite tables](../Sector/FiniteSelfMaps.lean), [charge](../Sector/ChargeSigns.lean) | `ensemble`, `yoneda` and `yoneda_inverse` reduce the tests to individual maps. `classify_tables` allows distinct nonzero species weights. `multiplier_comp` and `multiplier_inverse` give the group law. `symmetry_iff` gives the charge restriction through `weighted_iff`. |
| Theorem 6 · Minimal record | [States](States.lean) | `stable` and `unique_lift` transport the record. `minimal` factors every competing representation. `sufficient` tests the reading alone. |
| Proposition 7 · Balanced representation | [States](States.lean) | `balanced` proves the universal property on the quotient by partner moves. `changePartner`, `partner_natural`, `representable` and `postcompose` recover the records and transports. |
| Theorem 8 · Two blocks | [Blocks](Blocks.lean) | `rigidity` derives linearity from arbitrary maps. `fragmentation_map` returns to the original coordinates. `orbit` proves existence and uniqueness at full rank. |
| Theorem 9 · Annihilation | [Blocks](Blocks.lean) | `full_rank`, `reconstruction` and `uniqueness` prove both directions. The deficient-rank proof also handles a null vector that pairs to zero with itself. |
| Proposition 11 · Joint inputs | [Recovery](Recovery.lean) | `joint` compares the actual image with the product of marginal images on the allowed domain. |
| Theorem 12 · Transport and transfer | [Recovery](Recovery.lean) | `projections`, `graph_transport`, `graph_slices`, `transfer` and `transported_rule` give the family, graph and single-valued tests. |
| Theorem 13 · Overlap | [Recovery](Recovery.lean) | `gluing`, `union_graph` and `overlap` each reduce to `agree`. `same_images` treats equal prediction images. |
| Proposition 14 · Worst-case error | [Bounds](Bounds.lean) | `radius` and `slope` give the least achievable uniform error. This formulation also handles competitors with unbounded error. |
| Theorem 15 · Kernel interval | [Pion](Pion.lean) | `contrast`, `fixed_ratio` and `sharp_interval` derive the contrast and construct all admissible lifts. |
| Theorem 16 · Common rate | [Rates](Rates.lean) | `row_test`, `roots`, `rate_bound`, `sharp` and `two_groups` give the null test, Rolle bound, sharpness and the two-scale criterion. |
| Proposition 17 · Recoil rank | [Recoil](Recoil.lean), [Minor](Minor.lean), [Grids](Grids.lean) | `certify` proves the three determinants nonzero. `minor_line`, `mixed_line`, `normalized` and `path` give conditional injectivity. `midpoint` and `exchange` describe the exceptions. |
| Proposition 18 · Contexts | [Contextual](../Contextual.lean) | `ctxCongruence`, `ctxRel_le_ker` and `ctxCongruence_isGreatest` give the largest compatible relation. |
| Proposition 19 · Observation image | [Recovery](Recovery.lean) | `image_quotient` proves both triangles and uniqueness for a surjection of sets. |
| Proposition 20 · Partial evidence | [Label](../Label.lean) | `Report.asm_bounds` and `Report.grade_bounds_at` bound the ledger and grade for fixed labels and sound evidence. |
| Theorem 21 · Mixed affine comparison | [Mixed](Mixed.lean), [examples](Examples.lean) | `empty_iff`, `inverse`, `reduced`, `zero_row`, `branches`, `certificates`, `lifts`, `agreement` and `common_rule` establish the certificate mathematics. |
| Theorem 22 · Translated recoveries | [Bounds](Bounds.lean) | `translated`, `unbounded_gap` and `same_ledger` give singleton slices on every level, equal finite reports and arbitrary separation at every datum. |
| Proposition 23 · Flavor test | [Rates](Rates.lean) | `flavor` starts with the reduced equation after cancelling the DY factors. It proves the projection test, surjective case and local isolation by a nonzero derivative. |
| Proposition 24 · Transport of restrictions | [Recovery](Recovery.lean) | `transport_constraints` proves the joint-image identity on each allowed domain. |

## Reading the formal statements

**Operators and states.** The category is small. Naturality is expressed on generating arrows because every member of the image has such a representative. The probe assumption supplies every algebraic functional, with values embedded injectively at the test object. Physical states are a separate input. Statements about null differences are written as equality on every test vector.

**Two blocks.** Use the symmetric nondegenerate DY pairing B and the coordinates Z = V⁻¹WD. Then SIDIS evaluates B on F and Z, and the annihilation matrix divided by the known nonzero factor λ evaluates B on Z and Z. The maps in these coordinates are the same isometry. The response in the original coordinates follows by conjugating with V⁻¹W. The map F acts on linear combinations of columns, so equality of its bilinear forms is equality of all matrix entries.

**Rates and restrictions.** In the stacked data space every block vector is extended by zeros. A left-null row is a functional vanishing on the range. The exponents in `Rates` are the negatives of the evolution exponents. The sharpness construction uses the span of trial columns at prescribed rates. It proves sharpness for unrestricted real inputs. The optional positive change of basis and phenomenological choices of coefficients require separate arguments.

## Two computations with external inputs

**Proposition 17.** The numerical input consists of the first 13 rows and first 13 columns of the unrestricted derivative, scaled by positive row denominators. For each grid Lean checks an inverse modulo 101 and deduces a nonzero real determinant. The proof then works from the specified embedding of that minor, symmetric bilinearity, normalized endpoint shapes, shared nonzero first bin and bin coverage. The two profile variations obey their normalization constraints, leaving six directions each, with five mass directions. The conclusion is injectivity on these variations away from the midpoint. The link from the stored profiles and quadrature to the matrices, the bin conditions and the coordinate choice are external checks.

**Theorem 21.** The proofs work over a field. The reduced-array argument assumes an invertible row operation map and the stated pivot and zero-row identities. The Python elimination loop and the translation from input files to Lean are outside the proof. For the three supplied examples Lean independently checks the concrete identities over the reals, including the free directions for nonempty intersections. An arbitrary run requires its own certificate check.
