"""Kinetic variation and the gravitational part of the displacement bracket."""


import sympy as sp


def symmetric(prefix):
    x, y, z, u, v, w = sp.symbols(f"{prefix}0:6")
    return sp.Matrix([[x, u, v], [u, y, w], [v, w, z]])


a, b, B = sp.symbols("a b B", real=True)
P, S, dP = map(symmetric, ["P", "S", "dP"])
tr = sp.trace
h = sp.Symbol("h")
Q = P + h * dP
df = sp.diff(a * tr(Q * Q) + b * tr(Q) ** 2, h).subs(h, 0)
v = 2 * a * P + 2 * b * sp.eye(3) * tr(P)
assert sp.expand(df - tr(v * dP)) == 0

# In an orthonormal frame, the coefficient of tr(S) is integrated by parts.
bracket = B * tr((v - sp.eye(3) * tr(v)) * S)
assert sp.expand(bracket - 2 * a * B * tr(P * S) + 2 * B * (a + 2 * b) * tr(P) * tr(S)) == 0
assert sp.expand(bracket.subs({a: 1 / B, b: -1 / (2 * B)}) - 2 * tr(P * S)) == 0
print("Kinetic variation and curvature contraction passed (six directions).")
