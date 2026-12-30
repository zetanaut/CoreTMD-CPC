# First run

[Home](../../README.md) · [Learning paths](../README.md) · [Command index](../../examples/README.md)

Use the repository folder containing `pyproject.toml`, `coretmd/` and `calculations/`. If you have **only the S2 ZIP**, extract it and follow its [own instructions](../../calculations/README.md). The additional walkthroughs live in this repository.

## 1. Inspect a component

```sh
python3 --version
python3 -BS -m walkthroughs component
```

Python 3.9 or newer suffices. On Windows use an equivalent Python 3 executable. The flags prevent bytecode output and omit installed site packages. No environment activation, Internet connection or training is required.

Look for multipliers +1 and −1, then `2 x 3 x 1/2 = 3 (full)`. The two expected rejections at the end are useful. They show how an accidental second evolution and an inconsistent collinear input are detected before integration.

## 2. Inspect a machine-readable report

```sh
python3 -BS -m coretmd sharing examples/sharing.json
```

Two channels demand 2 and 1 from one scalar function at one node. The best compromise is 3/2 with a minimum maximum error of 1/2. Compare the obstruction and signed residuals against the [saved JSON](../../expected/sharing.json). Change the second target in a **copy** to 2 and run the command on your copy. The minimum becomes zero at this node. Extending this conclusion to a network across many nodes requires a joint parameter test.

## 3. Verify or explore

```sh
python3 -BS tools/check.py
python3 -BS -m walkthroughs
```

The first command checks the supplied files and runs the tests and examples. The second runs just the seven lessons. Use [full replay](../reproduction/README.md) for the paper calculations. [Bring a CSV](../replicas/README.md) to test the same logic with your own predictions.

## Troubleshooting

| Symptom | Action |
|---|---|
| `No module named coretmd` or `walkthroughs` | Return to the folder containing this repository's top-level README. Use `-m` as shown. |
| A decimal is rejected | Write `"0.1"` or `"1/10"` in exact JSON inputs. In Python construct numeric keys with `Fraction("0.1")`. Strings in response keys are labels. |
| Missing optional packages | Run the default replay first. NumPy and SciPy enter only the optional optimization. PDF generation uses a separate TeX installation. |
| An input differs from the supplied file | Keep edited inputs outside the reference tree. Use a fresh copy to reproduce the original calculation. |
| A comparison is unresolved | Check the scope first, then assess coverage. Adding evidence requires a scientific justification. |

For imports in an existing analysis, install the package into a dedicated environment with `python3 -m pip install .` and use Python **without** `-S`. Building the wheel needs setuptools 61 or newer and may require access to build dependencies. Keep the repository for the demonstrations and supplements.
