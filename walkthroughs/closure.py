from coretmd.affine import Affine, solve_mixed
q, anti = (1, 0), (0, 1)
one = Affine((q,), (0,), anti)
both = Affine((q, anti), (0, 0), anti)
for f in (one, both):
    r = solve_mixed(f, f)
    assert r.verify(f, f)
    print(r.status, r.witness, r.dual)
