# Bring your own joint predictions

[Home](../../README.md) · [Inference](../inference/README.md) · [Python API](../../coretmd/README.md)

Use this tutorial when each fit member predicts a set of observables and a scalar quantity you intend to carry into another calculation. The aim is to find a pair of members that agree on the supplied information but differ on the target.

## 1. Build a table with traceable rows

Keep one identifier for the complete input. It should let you retrieve the PDFs, fragmentation functions, evolution parameters, scale choices, nuisance shifts, selection rule and any imposed ties for that member. Compute the observations and proposed target **on that same member**. Separate marginal error bands lose this association.

The [sample CSV](../../walkthroughs/pions.csv) has the following form.

```csv
family,member,B,N
negative,left,27.7,20.2
positive,right,27.7,21.8
```

The [sample plan](../../walkthroughs/pions.json) declares B as the available prediction and N as the scalar target. A repeated member identifier is allowed across families. Within one family it must be unique.

## 2. Run the sample

```sh
python3 -BS -m walkthroughs.replicas walkthroughs/pions.json walkthroughs/pions.csv
```

Compare `families` with `pooled`. Each single-row sample leaves recovery unresolved. Pooling refutes exact recovery from B, with lower bound 4/5 and both member identifiers in `pair`. The lower bound applies to the submitted rows. The reader never asserts exhaustive coverage.

## 3. Adapt the plan

Copy both files into your analysis directory. Replace `situation`, `frame`, `accuracy` and `convention` with identifiers for your actual definitions, including units and binning. Enter the ordered list of numeric columns in `observation_columns` and a different column in `target_column`. For multiple bins this might be `["DY_00", "DY_01", "SIDIS_0"]`. Additional metadata columns in the CSV are ignored by the calculation.

Use the same command with your two paths. The [reader](../../walkthroughs/replicas.py) expects one common plan for all rows. Align schemes or compare the families separately if those definitions differ. A common column name alone cannot establish compatibility.

## 4. Interpret what changed

* Supply an additional measurement as an actual new prediction column computed for every row. Retain the same members. A missing conflict in this enlarged sample leaves the universal question open.
* Exact equality uses the numeric values supplied. Decimal text is parsed as a rational. Rounding to force a collision can create a false witness for the original calculation. Do not pass raw Monte Carlo output through a rounding threshold to manufacture exact equality.
* For nearby predictions specify a justified distance and maximum slope using [compare](../../coretmd/reuse.py). [The slope example](../inference/README.md) shows how the bound changes. A covariance choice and a slope are separate assumptions.
* A different question, such as finding the range over a likelihood cut, needs an explicit region or a newly declared family. Use the original response and selection procedure when evaluating that cut.
