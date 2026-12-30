# Reproduce the calculations

From the top of the repository, run the following with Python 3.9 or later.

```sh
python3 -BS tools/check.py --full
```

The program checks the supplied files, runs the [tests](../../tests/README.md) and [examples](../../walkthroughs/README.md), and repeats the calculations in [Supplement S2](../../calculations/README.md). It recalculates the two numerical figures and checks the recoil results at three integration resolutions. A successful run ends with `Checks complete.`

## What to compare

The exact calculations use rational arithmetic. For floating-point results, S2 lists the tolerances used in each comparison. Timings depend on your machine. The [paper guide](../paper/README.md) points to individual results and [tools/run.py](../../tools/README.md) lets you run them separately.

The E605 calculation starts with stored longitudinal coefficients and fitted profiles. To investigate the assumptions behind them, you can [reconstruct the inputs and train the networks](../../origins/README.md) or [repeat the smooth profile fits](../recoil/README.md). These steps require additional software. You can also [typeset the figures](../../figures/README.md).

## Work with a separate copy

To keep the reference calculation intact while changing inputs, run the command below with a new destination. It runs the full comparison and saves both supplements together.

```sh
python3 -BS tools/check.py --export build/paper-supplements
```

Extract the S2 ZIP in that directory and follow its README to run individual calculations. The package manual is also available [here](../../REFERENCE.md).
