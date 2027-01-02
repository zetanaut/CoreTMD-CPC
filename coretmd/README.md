# Mathematical interfaces

[Home](../README.md) · [Paper index](../guides/paper/README.md) · [CLI](../examples/README.md) · [Reference manual](../REFERENCE.md)

Start with the task, then open the source and its worked example. [Public imports](__init__.py) include `refine`, `audit`, `compare` and `solve_mixed`. Import the component and assembly types from their own modules.

| Article notation | Python representation | Obligation of the caller |
|---|---|---|
| τ, a selected operator component | [Component and MatchedPT](component.py) | Identify the operator, conventions and justified relation between staples |
| P, Q, presentations, and s, a compatible assignment | [Slot, Value, Plan](assembly.py) and named joint rows | Declare each complete construction including matching, member, scale, units and order |
| p, a selected reading, and a, an allowed calculation | [refine](record.py) takes state-to-value tables and state maps | Supply total maps on the chosen domain, plus valid relations and inverses |
| r, a record of readings after all routes | `classes`, `transport` and `decoder` from [refine](record.py) | Check that the declared routes cover the proposed use |
| A change of presentation and its inverse | [audit](transport.py) | Justify the maps on the ambient domain and define the evaluations at all tested inputs |
| O, the original response, and J, a proposed target | [Case, Family, Scope, Region, compare](reuse.py) | Align the units, conventions and physical meanings of the columns |
| Affine O and J on real vector spaces | [Affine, Mixed, solve_mixed](affine.py) | Supply exact coefficients, aligned rows and unrestricted coordinates |
| A restriction on joint states | [catalogue](catalogue.py) | Supply predicates, the ambient table and coverage evidence |

## Select the right test

| Input available | Decision | Worked example |
|---|---|---|
| A leg and its factors | Can the same plan assemble this value? | [Component](../guides/components/README.md) |
| Multiple readings and maps | Which states remain indistinguishable after every allowed operation? | [Records](../guides/records/README.md) |
| A proposed affine conversion of independent tables | Does it preserve both pairings under the stated hypotheses? | [Pairings](../guides/pairings/README.md) |
| Two fit domains and inverse maps | Do the domains correspond and do the responses commute? | [Transport](../guides/transport/README.md) |
| Exact response and target rows | Do equal responses force equal targets on the declared sample or domain? | [Inference](../guides/inference/README.md) |
| Two rational affine constructions | Do their images meet and do they admit a common target rule? | [Certificates](../guides/affine/README.md) |

## Domain-specific routines

[sharing.py](sharing.py) solves the one-node minimax problem. [profiles.py](profiles.py) computes the free-normalization bound, flavor comparisons and joint kernel contrast. [diagnostics.py](diagnostics.py) checks a separate fixed-normalization example and scalar controls. [study.py](study.py) evaluates the two partner models and scale charts. [pions.py](pions.py) and [spin.py](spin.py) implement the unpolarized and polarized reductions. [recoil.py](recoil.py) reads the [two tables](data/README.md). [__main__.py](__main__.py) dispatches the ten commands.

## Reading a result

A scope match is a declaration. A successful computation is conditional on those declarations. A sample can expose a bad conversion or conflicting target even when it cannot prove a universal statement. An analytic theorem may certify all inputs with specified properties. For the mixed affine comparison, `solve_mixed` constructs a certificate. Call `result.verify(left, right)` on the returned `Mixed` object to check the exact identities. The [affine command](affine.py) runs both steps. The supplemental [affine pairing check](../calculations/pairing.py) invokes Theorem 5 under a different set of hypotheses.

These are executable mathematical checks. No theorem prover is required to run this paper's software. The general QCD relations and theorems are justified in the article and its sources.
