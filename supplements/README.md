# Supplementary material

*The Core TMD and the Typed TMD* · Dustin Keller

For the web edition, open **`supplements/index.html`** in a browser after downloading the repository. Both supplements work offline.

## S1 · Recoil calculations and checks

[Read the PDF](recoil_checks.pdf) or [view the LaTeX source](recoil_checks.tex).

Two assignments of the proton and copper profiles reproduce the same 64 E605 bins in the reduced model. The first two sections follow what happens to the predicted proton–proton recoil fraction when the profiles are exchanged. Sections 3 and 4 examine other profiles and the cost of imposing a common shape. Section 5 repeats the comparison with smoother functions.

For the shape dependence in Table 6, compare the shared fit with the separate fit **within each family**. The score increase at the common fit and the upper bound along the entire interpolation are different quantities.

## S2 · Reproduce the calculations

[Download the ZIP](CoreTMD_CPC_Reproduction.zip) or [read the instructions](../calculations/README.md). S2 includes the software, data tables, fitted parameters, tests, reference results and both S1 files.

Extract the ZIP, open the `CoreTMD_CPC_Reproduction` directory in a terminal and run

```sh
python3 -BS reproduce.py
```

For the member counts, the free-normalization bounds and the joint kernel contrast, see the [profile walkthrough](../guides/profiles/README.md).

The calculation uses Python 3.9 or later and the standard library. If you have the full repository, you can also [run one calculation](../tools/README.md) or [rebuild the figures](../figures/README.md).
