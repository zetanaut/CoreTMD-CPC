# The Core TMD and the Typed TMD

Supplementary material by Dustin Keller

**S1** gives the derivations for the E605 example. Read [Recoil calculations and checks](recoil_checks.pdf) for the two recoil fractions, the effect of exchanging the profiles and the comparison with smooth fits. The [LaTeX source](recoil_checks.tex) accompanies the PDF.

**S2** contains the [software and numerical examples](CoreTMD_CPC_Reproduction.zip). Extract the ZIP and run the following in the `CoreTMD_CPC_Reproduction` directory with Python 3.9 or later.

```sh
python3 -BS reproduce.py
```

The program reports the memberwise profile errors, the bounds in Eq. (27) and the joint kernel contrast, then checks the recoil predictions using the supplied coefficients and fitted shapes. To change the inputs or repeat the optimization, follow the README in that directory.
