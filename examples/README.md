# Ten commands in Table 7

[Home](../README.md) · [First run](../guides/first-run/README.md) · [API](../coretmd/README.md) · [All paper checks](../guides/paper/README.md)

Use each command from the root. The result is JSON on standard output. Exact rational outputs are strings. The source tree includes the complete [expected reports](../expected/). Edit a copy of an input outside the reference folders when exploring a new case.

| Command | Input | Report and first field to inspect |
|---|---|---|
| `python3 -BS -m coretmd controls` | [Scalar examples](../coretmd/__main__.py) | [controls](../expected/controls.json) · `signs` and `common` |
| `python3 -BS -m coretmd affine examples/affine.json` | [Two log models](affine.json) | [affine](../expected/affine.json) · `status`, `predictions` and `targets` |
| `python3 -BS -m coretmd charts` | [Two scales](../coretmd/study.py) | [charts](../expected/charts.json) · `counts` and `witness` |
| `python3 -BS -m coretmd scheme examples/scheme.json` | [Moment domain](scheme.json) | [scheme](../expected/scheme.json) · `reset` and `stale_coefficient` |
| `python3 -BS -m coretmd sharing examples/sharing.json` | [Two flavors](sharing.json) | [sharing](../expected/sharing.json) · `minimum_error` and `obstruction` |
| `python3 -BS -m coretmd profile` | [Published parameters and Eq. (27)](../coretmd/profiles.py) | [profile](../expected/profile.json) · `free_normalization` → `lower_bound` and `fixed_shape_error` |
| `python3 -BS -m coretmd pions examples/pions.json` | [Pion nodes](pions.json) | [pions](../expected/pions.json) · `negative_from_pair` |
| `python3 -BS -m coretmd spin examples/spin.json` | [Spin coefficients](spin.json) | [spin](../expected/spin.json) · `solutions` and `both` |
| `python3 -BS -m coretmd study examples/partners.json` | [Partner assignments](partners.json) | [study](../expected/study.json) · `original` and `augmented` |
| `python3 -BS -m coretmd recoil` | [Data and weights](../coretmd/data/README.md) | [recoil](../expected/recoil.json) · `equal_bins`, `pp` and `predictions` |

## Make a controlled change

Copy [pions.json](pions.json) to a different folder. Reduce `nodes` to `["-1/5",0,"1/5"]`. If your test domain consists of exactly those three points, keep `exhaustive` true. At slope 1/4, `magnitude_from_pair.union.minimum_error` changes from 1/35 to 1/80. If you intend a sample of an interval, set `exhaustive` false. The witnessed bound remains available but the minimum over the full interval is unknown.

Inputs for exact arithmetic accept integers and quoted rational or decimal strings. The number 0.1 written as a JSON float can be rejected. A string used as a key in the Python API is a label. Use a fraction for a numeric key. [See the sample reader](../guides/replicas/README.md).
