"""Evaluate a finite catalogue on complete joint states, before projection."""
from .reuse import _name


def catalogue(states, selected, predicates, *, coverage=None):
    """Find restrictions shared by the selected subset and give counterexamples.

    states maps identifiers to complete inputs. Each predicate must be defined
    for every state. Coverage attests that both the ambient table and selection
    are complete for the declared task. No physical entailment is inferred.
    """
    if coverage is not None:
        _name(coverage)
    if isinstance(selected, str):
        raise TypeError("Expected a collection of identifiers")
    chosen = set(selected)
    if not chosen <= states.keys():
        raise ValueError("Unknown assignment")
    for key in states:
        _name(key)
    principal = set(states)
    included, findings = [], {}
    for name, test in predicates.items():
        _name(name)
        holds = set()
        for key, state in states.items():
            ok = test(state)
            if type(ok) is not bool:
                raise TypeError("Expected a Boolean predicate")
            if ok:
                holds.add(key)
        inside = next((key for key in states if key in chosen and key not in holds), None)
        outside = next((key for key in states if key not in holds), None)
        if inside is not None:
            status = "refuted"
        elif coverage is None:
            status = "unresolved"
        else:
            status = "verified" if chosen else "vacuous"
            principal.intersection_update(holds)
            included.append(name)
        findings[name] = dict(status=status, family_counterexample=inside,
                              ambient_counterexample=outside)
    return dict(coverage=coverage, findings=findings,
                common=included if coverage is not None else None,
                principal_ids=[key for key in states if key in principal]
                if coverage is not None else None)
