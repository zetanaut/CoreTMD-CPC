"""Compute a least sufficient record on finite settings with total moves."""
from collections import deque
from .reuse import _name, _key


def _classes(values):
    index = {}
    return {s: index.setdefault(v, len(index)) for s, v in values.items()}


def _split(node, raw, final, edges):
    # One pair split by refinement, and a shortest word distinguishing that pair.
    seen = {}
    for v, label in raw[node].items():
        u = seen.setdefault(label, v)
        if final[node][u] != final[node][v]:
            break
    else:
        return None
    start = node, u, v
    previous = {start: None}
    queue = deque([start])
    while queue:
        here = queue.popleft()
        p, s, t = here
        if raw[p][s] != raw[p][t]:
            word = []
            while previous[here] is not None:
                here, move = previous[here]
                word.append(move)
            return dict(pair=[u, v], word=word[::-1], at=p, ends=[s, t])
        for move, (q, action) in edges[p].items():
            there = q, action[s], action[t]
            if there not in previous:
                previous[there] = here, move
                queue.append(there)
    raise RuntimeError("Inconsistent refinement")


def refine(nodes, moves):
    """nodes[P][id] = reading. Each named move has source, target, map, optional inverse.

    Use one state per complete assignment. Only declare an inverse for an
    authorized change of presentation. This checks its algebra, not its origin.
    """
    if not isinstance(nodes, dict) or not nodes or not isinstance(moves, dict):
        raise ValueError("Supply node and move dictionaries")
    edges = {}
    raw = {}
    for p, readings in nodes.items():
        if not isinstance(readings, dict):
            raise TypeError("Expected state dictionaries")
        edges[_name(p)] = {}
        raw[p] = _classes({_name(s): _key(x) for s, x in readings.items()})
    for name, m in moves.items():
        if set(m) not in ({"source", "target", "map"}, {"source", "target", "map", "inverse"}):
            raise ValueError("Check move fields")
        p, q, f = m["source"], m["target"], m["map"]
        if p not in nodes or q not in nodes or not isinstance(f, dict):
            raise ValueError("Unknown node or missing assignment map")
        if set(f) != set(nodes[p]) or any(t not in nodes[q] for t in f.values()):
            raise ValueError("Move must be total and land in target")
        edges[p][_name(name)] = q, f
    for name, m in moves.items():
        if "inverse" in m:
            back = moves.get(m["inverse"], {})
            if (back.get("inverse") != name or back["source"] != m["target"]
                    or back["target"] != m["source"]
                    or any(back["map"][t] != s for s, t in m["map"].items())):
                raise ValueError("Invalid inverse declaration")
    c, steps = raw, 0
    while True:
        nxt = {p: _classes({s: (k, tuple(c[q][f[s]] for q, f in edges[p].values()))
                            for s, k in states.items()}) for p, states in c.items()}
        if nxt == c:
            break
        steps += 1
        c = nxt
    transports = {}
    for p in nodes:
        for name, (q, f) in edges[p].items():
            induced = {c[p][s]: c[q][t] for s, t in f.items()}
            transports[name] = [induced[i] for i in range(len(induced))]
    decoder = {}
    for p, labels in c.items():
        decoder[p] = [None]*len(set(labels.values()))
        for s, i in labels.items():
            decoder[p][i] = _key(nodes[p][s])
    routes = {name: {field: value for field, value in move.items() if field != "map"}
              for name, move in moves.items()}
    return {"strict_rounds": steps, "classes": c, "transport": transports,
            "routes": routes, "decoder": decoder,
            "counts": {p: [len(set(raw[p].values())), len(set(c[p].values()))] for p in c},
            "witness": {p: _split(p, raw, c, edges) for p in c}}
