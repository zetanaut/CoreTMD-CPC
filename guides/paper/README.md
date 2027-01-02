# Follow the paper

[Home](../../README.md) · [Walkthroughs](../README.md) · [S1 and S2](../../supplements/README.md) · [Mathematical tools](../../coretmd/README.md)

Use the links below to inspect the inputs and calculations for each result. For the mathematical statements see the [guide to the Lean proofs](../../lean/TypedCore/CPC/README.md), including what remains external for the recoil and affine calculations. To run the six Python listings from Section 7, see the [worked examples](../../walkthroughs/README.md).

## From statements to computations

| Article | Mathematical step | What to inspect or run |
|---|---|---|
| §§1–2 | Fix the operator, paths, scale choices, matching, PDF and measured quantities | [Component and assembly](../components/README.md) checks a declared matched pair, scalar roles and bin conventions. The forward limit and operator product expansion are physical inputs. |
| Definition 1, Theorem 2 and Corollary 3, §3.2 | Test whether the selected operator stays within its image under a comparison | [Two squares](../../figures/source/operator-squares.tex) and [rational closure example](../../walkthroughs/closure.py). The [record guide](../records/README.md) distinguishes probes from fitted states. |
| Proposition 4, §§3.2–3.3 | Distinguish eight changes of the operator from the two visible on a restricted family | [Sign changes](../../walkthroughs/core_actions.py) and the [evaluation diagram](../../figures/source/operator-evaluation.tex) |
| Theorem 5, §3.3 | With independent species tables, classify conversions preserving DY and SIDIS | [screen](../../calculations/pairing.py) checks rational affine proposals on all real inputs in this diagram. [Failures](../../calculations/pairing.json) include swapping two fractions. |
| Theorem 6, §§3.4–3.5 | Keep exactly the distinctions visible along the declared routes | [refine](../../coretmd/record.py), [charts](../../expected/charts.json), [records and partner checks](../../calculations/structure.py) |
| Proposition 7, §3.6 | Balanced evaluations descend to the quotient | [Pairing guide](../pairings/README.md) connects reciprocal changes to the product test and identifies what the graph assumes. |
| Theorems 8–9, §3.7 | Remove the species projections, classify the larger symmetry and test annihilation recovery | [Ordered and summed examples](../../calculations/products.json) and `summed_channels` in [structure.py](../../calculations/structure.py). The block classification is proved in the article. |
| Definition 10, Proposition 11, §§4.1–4.3 | Declare a construction and keep the same member in all its calls | [Slot and Plan](../../coretmd/assembly.py), [joint assignments](../../examples/partners.json) and `joint` in [structure.json](../../calculations/structure.json) |
| Theorem 12, §§4.4–4.6 | Separate transport of compatible states from a new prediction | [Transport guide](../transport/README.md), [two-reaction calculation](../../calculations/normalization.py), [moment conversion](../../coretmd/transport.py) |
| §5 | Test flavor sharing, the free-normalization bound in Eq. (27) and a joint kernel contrast | [Published parameters](../profiles/README.md), [reference values](../../expected/profile.json) and [one-node minimax solver](../../coretmd/sharing.py) |
| §6, observation and evolution | Separate resolved ambiguity from the null space of the bin response | [Two maps](../../figures/source/resolution.tex) and [common-rate example](../../walkthroughs/rates.py) |
| Theorem 13 and Proposition 14, §§6.1–6.3 | Glue rules on common images, bound the error at repeated or nearby responses | [compare](../../coretmd/reuse.py), [pions](../../coretmd/pions.py), `gluing` and `nearby` in [structure.json](../../calculations/structure.json) |
| Theorem 15, §6.4 | Determine a kernel contrast and its sharp positive interval | [Kernel walkthrough](../affine/README.md), [shift checks](../../calculations/structure.py) and [additional observations](../../calculations/resolution.py) |
| Theorem 16, §6.4 | Test which common rates can produce all measured combinations | [Three settings](../../walkthroughs/rates.py) and [exact solver](../../coretmd/affine.py) |
| §6.5 | Separate spin information from a sign choice or magnitude restriction | [Four solutions](../../expected/spin.json) and [predicate catalogue](../../coretmd/catalogue.py) |
| Proposition 17, §6.6 | Compute rank for the stored profiles and distinguish local and global tests | [Diagnostics](../../calculations/diagnostics.py), [recoil guide](../recoil/README.md) and [S1](../../supplements/recoil_checks.pdf) |
| §7 | Apply the formalism to an existing calculation | [Listings](../../walkthroughs/README.md), [ten commands](../../examples/README.md), [ensemble template](../replicas/README.md) |
| Appendix A, Propositions 18–19 | Keep composable distinctions or project to an observation image | [Record refinement](../records/README.md) and the `image_counts` example in [products.json](../../calculations/products.json) |
| Appendix B, Proposition 20 | Track what partial evidence leaves open | [Finite catalogue](../../coretmd/catalogue.py), [family tests](../../tests/test_families.py). Evidence for an unrestricted law remains an external premise. |
| Appendix C, Theorems 21–22 and Proposition 23 | Solve exact mixed affine equations, translate a recovery rule and study flavor sensitivity | [Solver](../../coretmd/affine.py), [certificates](../../tests/test_affine.py), `kernel` and `flavor` in [structure.json](../../calculations/structure.json) |
| Appendix D, Proposition 24 | Transport an evolution family with its boundary restriction | `reference` in [structure.py](../../calculations/structure.py) compares direct moments with 512-subinterval integration over 405 cases. |
| Appendix E | Specify input bins, weights, model and replay | [Provenance](../../DATA.md) and [supplements](../../supplements/README.md) |

## Tables and figures

| Table | Topic | Reproduction |
|---|---|---|
| 1 | notation | [Dictionary and finite interfaces](../../coretmd/README.md) |
| 2 | independent transport checks | [Scheme report](../../expected/scheme.json) |
| 3 | complete spin solutions | [Spin report](../../expected/spin.json) |
| 4 | stored profiles | [Recoil report](../../expected/recoil.json), [diagnostics](../../calculations/diagnostics.json) |
| 5 | path at three resolutions | [accepted.json](../../calculations/accepted.json) and S1 §2 |
| 6 | seven independent refits | [regularity.json](../../calculations/regularity.json), [mixtures and starts](../../calculations/refits.json) and S1 §5 |
| 7 | interfaces | [All commands, inputs and reference results](../../examples/README.md) |
| 8 | observation plans | [Correctness](../../calculations/resolution.json) and [recorded timings](../../calculations/timings.json). Re-time with `python3 -BS tools/run.py resolution --time`. |

[All eleven figures](../../figures/README.md) have editable sources. The [supplements](../../supplements/README.md) give the E605 derivations and the Python checks.
