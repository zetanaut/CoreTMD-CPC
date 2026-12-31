# Working with CoreTMD

[Run your first example](first-run/README.md) for instructions, expected output and help with installation. The examples below can also be read independently.

## Build a prediction

Start by [assembling one component](components/README.md). Follow the distribution from a fitted residual to the full value, checking the staple direction, evolution and collinear input. Then [change the scale](records/README.md) and see which distinctions between inputs matter at the new scale.

When you combine two components, [compare Drell–Yan, SIDIS and annihilation](pairings/README.md). The example shows why retaining separate flavor products can make a prediction possible when a single sum leaves it undetermined.

## Compare fits

[Inspect fitted shapes](profiles/README.md) to measure the cost of sharing a flavor profile and test a kernel contrast across radii.

[Change the coordinates of a fit](transport/README.md) and follow what happens to its parameter bounds. For your own analysis, [use a table of replicas](replicas/README.md) to look for two assignments that agree on the supplied predictions and differ on a target of your choice.

The [pion and spin examples](inference/README.md) show how an additional measurement can distinguish assignments. The [affine solver](affine/README.md) tests agreement over entire affine families, even when a finite sample misses the ambiguity.

## Examine the E605 example

[Follow the recoil calculation](recoil/README.md) from the measured bins to the comparison between shared and separate profiles. The [supplements](../supplements/README.md) give the derivations and the instructions for repeating the calculation.

For individual results, see [the paper guide](paper/README.md). For the complete calculation, see [reproduction instructions](reproduction/README.md). The [command examples](../examples/README.md) include input files and expected output for all ten commands.
