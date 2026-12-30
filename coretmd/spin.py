"""Exact two-flavor single-node Collins model in fixed sign conventions."""
from itertools import product
from .catalogue import catalogue
from .reuse import _number, Case, Scope, Family, compare


def numerators(u, d, fav, dis):
    """Two reduced SIDIS and two reduced pion-pair spin numerators."""
    u, d, f, r = map(_number, (u, d, fav, dis))
    return (4*u*f+d*r, 4*u*r+d*f, f*f+r*r, 2*f*r)


def branches(u, d, fav, dis):
    """All real solutions at the response of a rational input, provided f != +/- r."""
    u, d, f, r = map(_number, (u, d, fav, dis))
    y = numerators(u, d, f, r)
    if f == r or f == -r:
        free = [name for name, x in (("4u+d", f+r), ("4u-d", f-r)) if x == 0]
        raise ValueError("Free transversity combination(s): " + ", ".join(free))
    out = {}
    # The two square roots are known up to independent signs. This uses no
    # external convention for the sign of either fragmentation combination.
    for p, m in product((1, -1), repeat=2):
        a, b = p*abs(f+r), m*abs(f-r)
        plus, minus = (y[0]+y[1])/a, (y[0]-y[1])/b
        row = ((plus+minus)/8, (plus-minus)/2, (a+b)/2, (a-b)/2)
        if numerators(*row) != y:
            raise ArithmeticError("Inconsistent spin reconstruction")
        out[("+" if p > 0 else "-")+("+" if m > 0 else "-")] = row
    return out


def spin(u, d, fav, dis, d_bound):
    """Trace the influence of two illustrative assumptions on the interval for u."""
    bound = _number(d_bound)
    if bound < 0:
        raise ValueError("Use a nonnegative bound")
    rows = branches(u, d, fav, dis)
    scope = Scope("two valence flavors", "aligned pion node", "reduced leading terms",
                  "fixed transverse tensors", "(pi+,pi-,U,L)", "u transversity amplitude")
    tests = {"u positive": lambda row: row[0] > 0, "d bounded": lambda row: abs(row[1]) <= bound}

    def restrict(label, keep):
        cases = [Case(k, numerators(*v), v[0]) for k, v in rows.items() if keep(*v[:2])]
        family = Family(label, scope, cases, "all nondegenerate sign branches at this key")
        report = compare([family])["union"]
        identifiers = [c.identifier for c in cases]
        record = catalogue(rows, identifiers, tests, coverage=family.coverage)
        return dict(identifiers=identifiers, catalogue=record,
                    feasible=report["domain"]["status"],
                    targets=sorted({c.target for c in cases}),
                    minimum_error=report["lookup"]["minimum_error"])
    # Charge symmetry interchanges the transversity inputs for the neutron.
    neutron = {name: numerators(d0, u0, f0, r0)[0]
               for name, (u0, d0, f0, r0) in rows.items()}
    return dict(key=numerators(u, d, fav, dis), d_bound=bound, solutions=rows,
                neutron_pi_plus=neutron,
                unconstrained=restrict("all", lambda u, d: True),
                positive_u=restrict("u positive", lambda u, d: u > 0),
                bounded_d=restrict("d bounded", lambda u, d: abs(d) <= bound),
                both=restrict("both cuts", lambda u, d: u > 0 and abs(d) <= bound))
