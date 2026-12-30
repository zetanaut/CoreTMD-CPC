# Worked examples

[Home](../README.md) · [Tutorials](../guides/README.md) · [Use a fit sample](../guides/replicas/README.md)

Section 7 of the paper contains three short listings. These files preserve the listings verbatim. They assign Python variables. Run the corresponding lesson to see the checks and deliberate changes.

| Paper | Listing | Variable | Lesson |
|---|---|---|---|
| §7.1 | [assemble.py](assemble.py) | `f`, the full component | `python3 -BS -m walkthroughs component` |
| §7.1 | [transport.py](transport.py) | `r`, both transport checks | `python3 -BS -m walkthroughs transport` |
| §7.3 | [inference.py](inference.py) | `out`, the sample evidence | `python3 -BS -m walkthroughs inference` |

The [lesson code](__main__.py) also covers records, pairing maps, the affine comparison and recoil. Run `python3 -BS -m walkthroughs` to execute all seven. To inspect an individual result, run the following from the repository root.

```sh
python3 -BS -c "from walkthroughs.inference import out; print(out)"
```

## Try a replica table

The [plan](pions.json) names the observation and target columns of a [two-row sample](pions.csv). The [CSV reader](replicas.py) preserves the family and member identifiers. Its [tests](test_replicas.py) check ambiguity, additional information, malformed rows and accidental reuse of the target as a key.

```sh
python3 -BS -m walkthroughs.replicas walkthroughs/pions.json walkthroughs/pions.csv
```
