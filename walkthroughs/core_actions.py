from itertools import product
whole = list(product((-1, 1), repeat=6))
up = {s[::2] for s in whole}
fixed = [s for s in whole if s[:2] == (1, 1)]

def actions(z):
    return {tuple(a*b for a, b in zip(t, z))
            for t in up}

print(len(whole), len(up), len(fixed))
for z in [(1, 0, 0), (1, 1, 0), (1, 1, 1)]:
    print(len(actions(z)))
