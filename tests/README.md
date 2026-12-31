# Verification by scientific task

[Home](../README.md) · [Reproduction](../guides/reproduction/README.md) · [Supplement checks](../supplements/README.md)

```sh
python3 -BS -m unittest discover -s tests -v
python3 -BS -m unittest walkthroughs.test_replicas -v
```

The first command runs the original 53 package tests. The second runs four additional tests for the repository's CSV example.

| Suite | What it exercises |
|---|---|
| [test_tools.py](test_tools.py) | Finite component records, inverse routes, operator signs, assembly, hard factors, Jacobians, partial evidence, scopes and metrics |
| [test_affine.py](test_affine.py) | Exact mixed equations, certificates, single-family recovery, redundant rows and counterexamples |
| [test_families.py](test_families.py) | Converted supports, shared residuals, restrictions and polarized branches |
| [test_profiles.py](test_profiles.py) | Member counts, the endpoint change, invariance of Eq. (27) under normalization and the joint kernel contrast |
| [test_diagnostics.py](test_diagnostics.py) | Rapidity split, order, bin merging, profile and pion examples |
| [test_recoil.py](test_recoil.py) | Command reports, recoil replay and input checks |
| [test_replicas.py](../walkthroughs/test_replicas.py) | CSV evidence, extra measurements, malformed inputs and target leakage |

Run `python3 -BS tools/check.py --full` to include the numerical checks in S2, reference reports, figure sources and radial resolutions. This also exercises the printed listings. The S2 driver independently repeats the original suite using its nested software archive.
