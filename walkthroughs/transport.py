from coretmd import audit
a = {"A": (2,0), "B": (4,1)}
b = {"C": (2,0), "D": (5,1)}
r = audit(a, b,
    lambda p: (p[0]+p[1], p[1]),
    lambda q: (q[0]-q[1], q[1]),
    lambda p: p[0], lambda q: q[0]-q[1],
    left_coverage="two specified inputs",
    right_coverage="the two Q inputs")
