# CoreTMD

Python reference · Version 0.4.0

CoreTMD tests the relation between a QCD component, its realization in a fitted family and what the predicted observables determine. Its finite routines take joint assignments and operations from an analysis. The analyst supplies the physics of the operator definitions, schemes, applicable relations, domains and approximations. A correct conversion can coexist with a biased restriction of the fit family. A fully compatible family can still leave an inverse problem unresolved.

## Start offline

Unpack the archive and run these from its top directory with Python 3.9 or later. No installation, optimizer, PDF grid, network access or third-party runtime package is required.

```sh
python3 -BS -m unittest discover -s tests -v
python3 -BS -m coretmd affine examples/affine.json
python3 -BS -m coretmd controls
python3 -BS -m coretmd charts
python3 -BS -m coretmd scheme examples/scheme.json
python3 -BS -m coretmd sharing examples/sharing.json
python3 -BS -m coretmd profile
python3 -BS -m coretmd pions examples/pions.json
python3 -BS -m coretmd spin examples/spin.json
python3 -BS -m coretmd study examples/partners.json
python3 -BS -m coretmd recoil
```

The tests include all ten commands as subprocesses. Inspect `expected/` for full JSON reports. Exact scalar results are printed as rational strings. The inputs to `affine`, `scheme`, `spin` and `sharing` are integers or rational strings, such as `"0.1"` and `"1/10"`. Avoid JSON floats. The profile and recoil calculations use floating-point arithmetic where specified. Tests compare them within 1e-8 times the larger of unity and the magnitude of the reference. That tolerance concerns numerical regression only. The exchange test compares all 64 rates exactly on rationalized finite tables. See [DATA.md](DATA.md) for the data, model, training provenance and finer grids.

For imports from other projects use `python3 -m pip install .` in a virtual environment with setuptools 61 or newer available at build time. The installed package includes the recoil and profile input tables. Keep the source for examples, tests and reference reports. Omit `-S` for an installed package.

## Reproduce the expanded article

* `controls` gives the two rapidity-split readings, first-order coefficients and the weighted multiplicity examples in addition to the operator and interface checks. Compare `split.common` with `split.doubled_A` and `split.doubled_both`. A shared error need not affect this test.
* `profile` evaluates the Section 5 tests offline. In `ART23`, compare `row_zero` at b = 1 with `median_by_b` and `above_10_percent`. Errors are fractions. The key `free_normalization` gives the Eq. (27) lower bound and the error with the second shape held fixed. Both allow a free common factor. The small bisection problem in `fixed_normalization_example` instead fixes that factor. Its `minimax` of 0.00813481 applies only to the illustrative inputs. In `MAP22`, `joint_sd` uses one curve per member while `independent_sd` discards the correlations between radii. See [input definitions](DATA.md).
* `pions examples/pions.json` contracts two unpolarized pion charges and a pair at one node. Each branch is a restriction on the sign of the input parameter t. The observed pair yield and target negative-pion reading are both computed from the same state. At equal pair yields the proposed negative-pion values differ by up to 1.6. The union of the two listed families gives minimum worst-case error 4/5. Numerical units and the absolute-distance metric are fixed in this example.
* `recoil` returns both target definitions. The named `pp` entries give unconditional P_1 and P_1.6 and their ratio R_1 for A, B and T. The cut columns with suffix `_P` give the unconditional probabilities, gaps and margins. The original cut fields, `lower_bound`, `best` and `tied_at_one` use the conditional fraction below the cut given recoil below 1.6 GeV. Use `best_P` for unconditional cuts. The program reads both weight rows. The first gives the two exchanged assignments. The second gives the separately fitted common profile. The stored records include the data values, effective errors, mass indices, predictions and weighted residuals needed for both panels of the figure. Run time and the input assumptions are documented in [DATA.md](DATA.md).

To test finite sensitivity, first use `["-1/5",0,"1/5"]` as the node list, then use the supplied five nodes. Read `magnitude_from_pair.union.minimum_error` at slope 1/4. The answers are 1/80 and 1/35. The larger table includes a mathematically identified extremizing pair. Sampling alone cannot establish coverage of the full interval. The `exhaustive` flag means that the specified finite grid itself is the complete test domain. Set it to false or omit it for a sample. Then `minimum_error` remains null and `lower_bound` still reports the witnessed obstruction.

## Solve the mixed affine equations

Use this comparison when two constructions have the same observation rows in the same order and units. In each construction give the affine observations Bz + b and scalar target mz + c. Each parameter vector ranges freely over a real vector space. Use integers, rational strings or Python Fractions as coefficients. A change of coordinates must be justified before using this model for a restricted domain. The solver does not impose inequalities, estimate experimental errors or take logarithms of data.

```python
from coretmd import Affine, solve_mixed

a = Affine(B=[[1, 1]], b=[0], m=[1, 1], c="1/8")
b = Affine(B=[[2]], b=[1], m=[2], c="9/8")
result = solve_mixed(a, b)
assert result.verify(a, b) and result.status == "agree"
print(result.dual, result.intercept)  # target is the prediction plus 1/8
```

Write L = [B_left, -B_right], d = b_right - b_left. The parameter vectors are concatenated in that order. The result supplies a certificate which `verify` checks by direct multiplication.

* `empty` gives a row h in `dual` with hL = 0 and hd = 1. The two images are disjoint. Compare a construction to itself for a test of individual recovery.
* `agree` gives the common target rule `dual` times the observation vector plus `intercept`. The extension off the two images need not be unique.
* `disagree` gives a joint `witness` at equal predictions with unequal target values. The command also prints these predictions and both targets.

For either nonempty outcome, all mixed solutions are `origin` + (I − G L)t with t arbitrary. The certificate checks L times the origin equals d and L G L = L. Hence the matrix multiplying t maps onto the kernel of L and fixes it pointwise. Gauss–Jordan elimination uses exact rationals. Large dense systems may be expensive.

In `examples/affine.json` the coordinates are the two base-four log proton multipliers, K, the first base-four log pion contraction and the free splitting coordinate. Fixing the difference between the two log contractions at 1/8 or 1/6 places that constant only in the fifth observation. Each model alone determines K. Run `python3 -BS -m coretmd affine examples/affine.json` to see both models reproduce the same five log readings with a kernel difference of −1/24. See `tests/test_affine.py` for individual recovery, a free pion ratio, incompatible images, redundant equations and disagreement missed by testing a single assignment.

## Compare two schemes or reference choices

Give each joint input a stable identifier. Put every required coordinate in a tuple in canonical order. At a common accuracy supply mutually inverse conversions on the ambient domain and the two evaluations in common units. The `audit` routine tests two distinct assertions.

* `support` checks whether the conversion takes the complete supported states of one family onto the other. Parameters need not be unique.
* `response` checks whether the two evaluations agree at corresponding inputs. Both must be defined on the converted union, even for a member excluded by the other fit. Otherwise restrict to an explicit common domain first.

```python
from coretmd import audit
a = {"A": (2,0), "B": (4,1)}
b = {"C": (2,0), "D": (5,1)}
r = audit(a, b,
    lambda p: (p[0]+p[1], p[1]),
    lambda q: (q[0]-q[1], q[1]),
    lambda p: p[0], lambda q: q[0]-q[1],
    left_coverage="two specified inputs",
    right_coverage="the two Q inputs")
assert r["support"] == r["response"] == "verified"
```

Replace `(5,1)` by `(4,1)`. Support fails while the response comparison succeeds. A wrong inverse is an input error. Coverages are assertions about finite tables. Omit both for ordinary samples. A missing state in an incomplete destination is a diagnostic, not a certified exclusion. A witnessed response disagreement survives incomplete coverage. Identifiers are strings. Raw strings within an API state are symbolic labels. Use `Fraction("3.6")` for a numerical value.

The file [scheme.json](examples/scheme.json) tests the article's normalized fourth-moment mixing example. The singlet moment in scaled units is x and the scaled gluon contribution is y. The new singlet coordinate is x+y. The old and new rows evaluate x and (x+y)−y. Check the source box, the transported band and the copied bounds separately. The transformation of states is tested on a finite tensor grid. The allowable y intervals at each response are computed by analytic inequalities, including for off-grid observations.

The edited intervals must be nondegenerate, the y lower bound nonnegative, and the positive step must divide both widths. In the supplied case there are 231 members, 55 discarded and 55 introduced by copying the bounds. Keeping an untransformed coefficient gives 210 incorrect evaluations. At response 3.6, copying the bounds replaces [0,1] by [0,0.4]. At 4 it replaces the interval by the singleton 0. The example concerns reduced coordinates. It supplies neither a global PDF fit nor a general scheme kernel.

## Test a shared residual before training

In [sharing.json](examples/sharing.json) each channel lists [target F, coefficient c] in the same convention at the same node. The coefficient multiplies a common, unconstrained real G. The exact solution minimizes the maximum absolute residual over channels. The two supplied channels require at least 1/2 error with optimizer 3/2. The report gives the binding channel or pair, an optimal interval, one witness and signed residuals. A zero coefficient imposes its target's magnitude as a floor. Two null endpoints indicate the whole real line. A restricted network can do worse. Repeat the test across nodes to locate obstructions. Success at each node does not imply one shared parameter vector realizes the witnesses.

## Separate spin information from restrictions

[spin.json](examples/spin.json) fixes one aligned pair of transversities and favored/disfavored Collins coefficients in reduced units. The calculation assumes two light flavors in fragmentation, valence-only transversity, pion charge conjugation and isospin, common scales and tensor conventions. Spin numerators at a node are stronger inputs than binned ratios. The program evaluates the two SIDIS and two pion-pair channels, reconstructs the four real branches at this key using independent signs of F+D and F−D, and checks every branch by substitution. For F equal to ±D a diagnostic identifies the free transversity combination. The routine accepts a rational generating state, not arbitrary noisy or infeasible data.

For the supplied input the four numerators are 26, −19, 13 and −12. With positive u only, two u values survive, 2 and 1/4. Imposing |d| ≤ 2 as well singles out 2. This illustrative cut has no claim to be a QCD bound. A charge-symmetric neutron reading separates the interchange branches while preserving the simultaneous reversal. This exercise provides no inference on a full experimental fit.

`catalogue(states, selected, predicates, coverage=...)` evaluates each named Boolean predicate on joint states before projection. With coverage it returns every predicate holding across the selected family and the identifiers satisfying their intersection in the ambient table. A counterexample to a predicate in the ambient table is a witness about that table only. It is not automatically a physically lawful QCD completion. Without coverage only failures are conclusive. Keep a vacuous finding for the empty selection separate from a nonempty determination. See the `catalogue` entries in the spin report.

## Check a fit table

A **case** stores a complete assignment identifier, the information the recipient will have, and the scalar target they want to predict. The identifier should resolve to the original joint input. A family groups alternatives in a common convention. The default input below is a sample.

```python
from fractions import Fraction as F
from coretmd import Case, Family, Scope, compare

scope = Scope("one quark", "reference node", "reduced products",
              "unit couplings", "(DY,SIDIS)", "proton F")
cases = (Case("fit A", (4, 4), 4), Case("fit B", (4, 4), 2))
table = Family("two witnesses", scope, cases)
result = compare([table], error=F(1, 10))["union"]["lookup"]
print(result["status"], result["lower_bound"], result["minimum_error"])
# refuted 1 None
```

Any estimate using only the released pair (4,4) misses one target by at least one unit. The lower bound is informative even though the full minimum is unknown. If your key contains a vector of computed rates, use a tuple. Treat two externally stored predictions as exactly equal only with justification. Do not round to force agreement. Convert decimal values with `F("0.1")`, or use `F.from_float(x)` for the exact binary value. Raw strings in a `Case` reading denote symbolic labels, so `"1"` and `1` in a key are distinct. Use one consistent type per coordinate and a typed serializer for mixed keys. Targets use integers, fractions or numeric strings. The JSON study computes numeric products from integers and rational strings. It rejects floating-point literals and duplicate fields.

* Use `compare([family1, family2])` to check each family and their union. A mismatch of situation, frame, accuracy, convention, response or target leaves the union unresolved. Align convention and units outside the tool first. Assign scope identifiers that point to actual definitions.
* `coverage` is a provider's explanation of finite exhaustiveness. Omit it for replicas, local optima, random trials or an incomplete scan. With coverage, an empty domain gives a vacuous lookup. A nonempty finite domain gives the exact minimum error. A rule is returned if the requested tolerance is attainable. Without coverage, a conflicting pair refutes a claim and silence leaves it unresolved.
* A `Region(name, predicate)` filters only the reported range on original readings. The lookup still uses the whole domain. To restrict that domain, filter cases and reconsider coverage.
* Supply `key=("tagged", lambda name, c: (name, c.reading))` to keep family identity. This makes more information available without establishing the right choice of family. The optional `lipschitz=(L, distance)` assumes a metric on the chosen keys. The caller must justify its units and triangle inequality. The routine checks diagonal values, positivity and symmetry on observed keys. Pairwise work grows quadratically in distinct keys.

## Edit a joint construction

In [partners.json](examples/partners.json) the two branches take the same proton in the reduced products `F*partner` and `F*D` after the stated unpolarized staple relation. One state lists `U, B, G, a, partner, D`, with `F = U*B*G` at reference and `a*F` at the second scale. Use positive `a`. In this example both branches supply the same two responses by rescaling the partners.

* `original.union.lookup` returns the two conflicting witnesses and minimum error 1 for the four declared points.
* `augmented.union.lookup` appends an idealized partner reading D² and recovers F exactly on the four points. This exercise makes no claim about extracting D² from a measured cross section.
* Copy the input and remove `coverage` in both families. The first conflict remains. The successful second comparison becomes unresolved. Keep only one branch to see why that branch alone could look decisive.
* `inputs` retains the exact construction as declared. Each record identifier maps to one family and case via `index`. Assumptions, sources and selection statements in the file are declarations. The software treats the operator, units, reduction and scalar convention in this demo as fixed. Use the general API above to compare other situations.

## Check the record and the assembly

`refine(nodes, moves)` consumes `nodes[setting][state_id] = reading` and named generator dictionaries with `source`, `target` and `map`. The latter maps every source identifier to a target identifier. Declare `inverse` on both directions of a reversible pair. Use exact labels. Restrict to the common domain or explicitly model a detectable failure. Totality and declared inverses are checked. Supply valid composition relations and justify the physics before calling.

```python
from coretmd import refine
nodes = {"P": {"u": 1, "v": 1}, "Q": {"x": 2, "y": 3}}
moves = {"change": {"source": "P", "target": "Q",
                    "map": {"u": "x", "v": "y"}}}
r = refine(nodes, moves)
c = r["classes"]["P"]["u"]
assert r["decoder"]["Q"][r["transport"]["change"][c]] == 2
assert r["witness"]["P"]["word"] == ["change"]
```

Labels are local to a setting and run. Use `routes` for the endpoints and `decoder` for the readings. A shortest word for one split pair is returned per affected setting. The charts demo has twelve states at each end, including a spectator. The low and high readings start with three and four classes, respectively. Both end with five. The zero trajectory drops the evolution multiplier. Mark it separately if the recipient needs it there. The result determines the declared readings and transports. Joint operations and partner domains are still needed.

`component.bind` requires identical components or a supplied `MatchedPT` premise in its restricted quark example. It returns the scalar multiplier. `assembly.Plan` expects a tagged residual at one coordinate. Use one `Slot` per role, argument, PDF and prescription within a joint assignment. A complete value passed back as a residual fails. `compatible_residuals` intersects identifiers across nodes for fixed new U and B per node. For replica-dependent U or B run each assignment's own `Plan.assemble` before intersecting. `contract` and `pion_node` check scalar allocations given the caller's explicit conventions. They do not compute Wilson coefficients or establish operator identities.

## Citation

Dustin Keller, *CoreTMD. Finite tests of component transport and reuse*, version 0.4.0, accompanying software archive. See [CITATION.cff](CITATION.cff) and credit the sources in [DATA.md](DATA.md) when using the recoil example.
