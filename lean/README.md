# Checking the mathematics with Lean

The [guide to the 22 results](TypedCore/CPC/README.md) links the statements in the article to their Lean proofs. Start with [the pion example](TypedCore/CPC/Pion.lean). It uses all five responses and constructs a fit at every allowed value of the kernel. The result applies to the specified response model.

## Run the checks

Install [Lean with elan](https://lean-lang.org/install/). From the directory containing this file, run

```sh
lake exe cache get
lake build
python3 -B scripts/audit.py
```

The first run downloads Lean 4.36.0 and the mathlib dependencies pinned in `lake-manifest.json`. The source files and the numerical certificates are included here. No data download or Python package installation is needed for the proof check. The final command asks Lean which axioms each listed declaration uses and writes the answers to `audit/axioms.md`. It allows only propositional extensionality, classical choice and quotient soundness. An empty list is also valid.

To inspect one result, open `TypedCore/CPC/Pion.lean` in a Lean editor or run

```sh
printf 'import TypedCore.CPC.Pion\n#print TypedCore.CPC.Pion.fits\n#check TypedCore.CPC.Pion.fixed_ratio\n#print axioms TypedCore.CPC.Pion.sharp_interval\n' | lake env lean --stdin
```

In `fits`, the argument `true` requires all three pion amplitudes to be positive. With `false`, only the two contractions entering the logarithms must remain positive. Compare `fixed_ratio` with `sharp_interval` to see how the restriction changes the allowed kernels at fixed predictions.

## Rebuild the numerical certificates

These optional commands use a checkout of CoreTMD-CPC containing the Python library and example inputs. Set `repo` to that checkout. Use `..` when running inside its `lean` directory.

```sh
repo=..
python3 -BS scripts/cpc_affine.py "$repo" > .lake/affine.lean
cmp .lake/affine.lean TypedCore/CPC/Examples.lean
lake env lean .lake/affine.lean
python3 -BS scripts/cpc_minors.py "$repo" > .lake/minors.lean
cmp .lake/minors.lean TypedCore/CPC/Grids.lean
lake env lean .lake/minors.lean
```

The affine examples cover an empty intersection, a constant target, a shared rule $2y+1$, a difference along a free direction and a difference already present at the chosen solution. In the free-direction example the targets agree at the particular solution returned by the solver. The second input can vary without changing the prediction, so agreement there gives the wrong answer for the family.

For another pair of affine models, pass a JSON file as the second argument to `cpc_affine.py`. For example,

```sh
python3 -BS scripts/cpc_affine.py "$repo" "$repo/examples/affine.json" > .lake/custom.lean
lake env lean .lake/custom.lean
```

The generated identities test the returned certificate over real parameter vectors. Inspect the displayed coefficients against the input file. For the recoil calculation, the integer matrices come from row scaling after converting finite quadrature values to rationals. Floating-point evaluations can differ across platforms. A different matrix requires a fresh check and comparison of the inputs.

## What the checks establish

Lean checks deductions from stated hypotheses. Which operator comparisons are physically allowed, which states can be prepared and whether a measurement meets the hypotheses require separate evidence. The Python programs generate the finite inputs. The checks of those inputs do not verify the interpreter, the full elimination program, floating-point quadrature or the experimental model.
