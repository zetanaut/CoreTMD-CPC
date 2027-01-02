# CoreTMD

CoreTMD is a Python library for comparing extractions of transverse-momentum-dependent parton distributions and fragmentation functions (TMDs). It accompanies *The Core TMD and the Typed TMD* by Dustin Keller.

Two fits can agree on every measured bin and still give different predictions when you use one fitted function in a new reaction. CoreTMD lets you trace the difference to a choice of inputs, a restriction on the fit, or information the measurements leave undetermined.

## Try a change of convention

Run this example from the top of the repository with Python 3.9 or later. It works offline without installation. The [first run guide](guides/first-run/README.md) also shows how to import the library into an existing analysis.

```sh
python3 -BS -m walkthroughs transport
```

Suppose a fit uses two parameters *x* and *y*, and predicts *x*. In the new coordinates *u = x + y* and *v = y*, the prediction is *u − v*. The point (4, 1) moves to (5, 1). Keeping the old upper limit of 4 now excludes that point, even though the prediction there is still 4.

Look at the two columns in the output. **Support** tells you whether the two fits allow the same states after conversion. **Response** tells you whether corresponding states give the same prediction. Copying the old limit fails the first test. Keeping the old coefficient fails the second.

[Work through the example](guides/transport/README.md) or [try your own fit replicas](guides/replicas/README.md).

## From a TMD to a prediction

The **Core TMD** consists of a projected operator on test functions and its images under the specified QCD comparisons. The [operator example](guides/records/README.md) tests whether a conversion stays within one component or requires a larger block. The **Typed TMD** specifies how an analysis realizes it, including the accuracy, compatible inputs, fit restrictions and inference procedure.

The [worked examples](guides/README.md) start with a single component and move on to Drell–Yan, semi-inclusive deep inelastic scattering, annihilation and spin asymmetries. You specify the physical relations and their domain. The [Python library](coretmd/README.md) checks finite constructions and solves affine comparisons exactly.

## Test a published parametrization

```sh
python3 -BS -m coretmd profile
```

[Follow the calculation](guides/profiles/README.md) to compare a mean parameter vector with individual fit members and to distinguish a constraint on the shape from information in the data. The inputs are included. No fit or network access is required.

## Check a proof

The [Lean project](lean/README.md) includes a [guide to the 22 mathematical results](lean/TypedCore/CPC/README.md). Start with the kernel interval or inspect the checks on the affine and recoil calculations. The guide identifies the physical assumptions and the inputs supplied by Python. Lean is optional for running CoreTMD. These proofs were added after the archived Python release 0.4.1.

## Reproduce the paper

The [supplements](supplements/README.md) cover the E605 derivations and the numerical calculations. Open `supplements/index.html` in a browser after downloading the repository. For a specific result, [find the corresponding theorem, table or figure](guides/paper/README.md).

```sh
python3 -BS tools/check.py --full
```

This runs the tests and examples and recomputes the reported comparisons from the supplied inputs. [Repeating the fits](origins/README.md) is optional.

## Citation and license

Dustin Keller (2026). *CoreTMD. Finite tests of component transport and reuse* (version 0.4.1). Zenodo. [doi.org/10.5281/zenodo.25856434](https://doi.org/10.5281/zenodo.25856434)

The original software is available under the [MIT License](LICENSE). If you use a worked example, please also cite its [experimental data and fit inputs](DATA.md). Those inputs retain their own terms.
