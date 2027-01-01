# 2 · Compute a component record

[Guide index](../README.md) · [Theorem 6 and Appendix A](../paper/README.md) · [Next → Pairings](../pairings/README.md)

Two states can have the same proton value at the reference scale and different values after evolution. An export that retains just the first value would be ambiguous for the second use.

```sh
python3 -BS -m walkthroughs records
python3 -BS -m coretmd charts
python3 -BS tools/run.py structure
```

## Smallest example

| State at P | Reading at P | After `change` | Reading at Q |
|---|---:|---|---:|
| u | 1 | x | 2 |
| v | 1 | y | 3 |

`refine` begins with one class at P. It splits that class because the images at Q differ. The shortest distinguishing word is `["change"]`. Set both destination readings to 2 and the split disappears. [Inspect the executable example](../../walkthroughs/__main__.py).

For a presentation P, let `nodes[P]` map each complete state identifier to its selected reading. For every generator give its source, target and value on **each** source state. Align domains first. Declare an inverse only when both directions exist. [refine](../../coretmd/record.py) checks endpoints, totality and declared inverses. The caller supplies the remaining physical and composition relations.

## Read a result as a commuting calculation

1. Start from `classes[P][state]`.
2. Use `transport[change][label]` to obtain the destination label.
3. Read `decoder[Q][destination_label]`. It must equal the direct reading at the mapped state.

Each round keeps the old class and the destination classes for all outgoing maps. After m rounds, equality tests every route of length at most m. Once a finite partition stops changing, longer words cannot split it. The numeric labels are local. Never compare label numbers from independent runs.

## Why the context matters

The [two-chart report](../../expected/charts.json) starts with 12 states per chart and 3 and 4 visible classes. Looking across both scales leaves 5 classes at each end. At zero, changing the multiplier alone is invisible to these readings. If the multiplier itself is a required output, add it explicitly.

In [structure.json](../../calculations/structure.json), `records.with_members` adds partner replies, including an explicit inadmissible case. The initial counts 10 and 8 both become 10. A forbidden input and a permitted zero carry different information. The same file's `transport_test` keeps the joint support and evaluations but takes one proton value to two different answers. This is the obstruction to exporting that conversion as a map on the proton alone.

## What the individual operator adds

Use `python3 -BS -m walkthroughs.core_actions` from the repository root to count changes of a component. The first line gives 64 transformations of two flavors at three radii, eight actions on the up-quark table and 16 transformations fixing both flavors at the first radius. The next lines show 2, 4 and 8 actions on inputs with one, two and three nonzero entries. Try a row of zeros. Only one action is visible. The software checks the supplied sign model. Which signs a physical comparison permits is a separate question.

Definition 1 starts from the projected operator on test functions. Pull it back along each admitted comparison and retain the restrictions under composition. Evaluating these insertions on chosen states can discard distinctions. A record for specified uses can discard more.

Try `python3 -BS -m walkthroughs.closure`. With independent quark and antiquark coordinates the first test keeps only the quark. The probes (0, 1) and (0, 0) agree there and differ on the pulled-back antiquark. Retaining both coordinates gives a reconstruction row (0, 1). This tests the right square of the [operator diagram](../../figures/source/operator-squares.tex). For the left square, check that the proposed map on tests gives that same insertion. The analyst supplies the identities and maps. The probes need not be available physical states.
