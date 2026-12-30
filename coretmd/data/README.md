# Recoil inputs

[Home](../../README.md) · [Sources and units](../../DATA.md) · [Recoil walkthrough](../../guides/recoil/README.md)

Both tables use a fixed order. The bin table begins with a commented header. The network table has no header.

| File | Shape | Contents |
|---|---|---|
| [e605_bins.csv](e605_bins.csv) | 64 × 6 | Mass index, radial bin index, bin center in GeV, measured yield per nucleon, effective error, fixed longitudinal coefficient |
| [n1_weights.csv](n1_weights.csv) | 2 × 55 | Five mass factors and two 25-entry network blocks. Row 1 supplies A and B. Row 2 supplies T. |

The effective error includes the 5% proxy term. The final column of the first file is a model calculation. For the original experimental source see [Moreno et al.](https://doi.org/10.1103/PhysRevD.43.2815) and [HEPData v1, Tables 17–21](https://doi.org/10.17182/hepdata.22831.v1). [Input reconstruction](../../origins/README.md) traces the original 74 rows and the initial training separately from replay.
