# 4 · Separate a change of convention from a fit restriction

[Guide index](../README.md) · [Theorem 9 and Table 2](../paper/README.md) · [Next → Inference](../inference/README.md)

Scheme covariance tells you how a component and its partners change. Invariance tests the physical evaluation after those changes. A further question determines whether two fits still permit the same complete assignments.

```sh
python3 -BS -m walkthroughs transport
python3 -BS -m coretmd scheme examples/scheme.json
python3 -BS tools/run.py normalization
```

## Read the two checks

The [second listing](../../walkthroughs/transport.py) sends (x,y) to (x+y,y). The original observable is x and the converted observable is the first coordinate minus the second. The corner (4,1) therefore moves to (5,1). On the supplied finite tables [audit](../../coretmd/transport.py) checks both round trips, both inclusions of the supports and the evaluations on the converted union.

| Example | `support` | `response` | Inspect in the [report](../../expected/scheme.json) |
|---|---|---|---|
| Transport the family | verified | verified | `transported` |
| Copy the original rectangle | refuted | verified | `reset` loses 55 and adds 55 states relative to 231 |
| Keep the stale coefficient | verified | refuted | `stale_coefficient` has 210 response conflicts |

At response 3.6 the transported range of the second coordinate is [0,1]. Copying the bounds gives [0,0.4]. Both evaluations can agree on corresponding states while a prediction involving that coordinate changes. The article derives the continuous slice separately from the finite grid check.

For the [two-reaction example](../../calculations/normalization.json) copying the grid removes 12 of 16 transported rows and introduces 12. Failing to convert the other hadron gives 16 evaluation failures on the correct support. In Appendix D the increment between external scales 5 and 10 GeV is $g_2\ln 2$. The original lower limit still depends on the transverse radius.

## Before fitting

```sh
python3 -BS -m coretmd sharing examples/sharing.json
python3 -BS -m coretmd profile
```

The [sharing test](../../expected/sharing.json) solves the scalar minimax problem for a common residual G at one node. An optimizer with unlimited flexibility still cannot go below 1/2 in this example. A zero obstruction at every node is a necessary check when a single network must serve all nodes.

The [profile test](../../expected/profile.json) asks whether one specified shape can meet three required values. Matching the endpoints and optimizing all three jointly give different tests. Read `minimax` for the latter, about 0.008135 in relative units. This bound is local to the specified shape and nodes.

For fitted samples, omit coverage unless you can justify a complete finite domain. A missing mate then has limited force. An actual mismatch of two defined responses is still evidence against the proposed evaluation identity.
