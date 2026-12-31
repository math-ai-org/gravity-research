"""Off-shell lapse test on a 3-torus. All 3x3 components vary; fields
are independent of z. Differentiate the full Ricci functional by a
complex step, independently of the expected continuum answer.
"""
import numpy as np
import sympy as sp
from itertools import product

idx = range(3)


def test(n, b):
    a = 2 * np.pi / n
    x, y = np.meshgrid(a * np.arange(n), a * np.arange(n), indexing="ij")

    def d(i, f):
        if i == 2:
            return np.zeros_like(f)
        return (np.roll(f, -1, i) - np.roll(f, 1, i)) / (2 * a)

    def matrix(xx, xy, xz, yy, yz, zz):
        return np.array([[xx, xy, xz], [xy, yy, yz], [xz, yz, zz]]).transpose(2, 3, 0, 1)

    s, c = np.sin, np.cos
    g = matrix(
        1 + 0.12 * c(x),
        0.09 * s(x + y),
        0.04 * c(y),
        1 - 0.1 * c(y),
        0.07 * s(x),
        1 + 0.09 * s(x - y),
    )
    p = matrix(
        0.45 + 0.3 * c(x),
        0.12 * s(x - y),
        0.19 * s(x + y),
        0.21 + 0.13 * c(y),
        0.21 * c(x),
        0.13 * s(y),
    )
    N = 1 + 0.18 * s(y) + 0.09 * c(x - y)
    M = 0.5 + c(x) + 0.4 * c(y) + 0.2 * s(x + y)
    inv = np.linalg.inv(g)
    root = np.sqrt(np.linalg.det(g))
    tr = np.trace(p @ g, axis1=-1, axis2=-2)
    v = 2 * (g @ p @ g - b * tr[..., None, None] * g) / root[..., None, None]

    def potential(q):
        gi = np.linalg.inv(q)
        dq = np.array([d(i, q) for i in idx])
        # C[a,b,l] = Gamma_{l ab}, with the remaining field indices first.
        C = np.array(
            [
                [
                    (dq[i, ..., j, :] + dq[j, ..., i, :] - dq[..., i, j].transpose(1, 2, 0)) / 2
                    for j in idx
                ]
                for i in idx
            ]
        )
        G = np.einsum("xykl,ijxyl->kijxy", gi, C)
        R = np.array(
            [
                [
                    sum(
                        d(k, G[k, i, j])
                        - d(j, G[k, i, k])
                        + sum(G[k, k, l] * G[l, i, j] - G[k, j, l] * G[l, i, k] for l in idx)
                        for k in idx
                    )
                    for j in idx
                ]
                for i in idx
            ]
        )
        return -np.sqrt(np.linalg.det(q)) * np.einsum("xyij,ijxy->xy", gi, R)

    h = 1e-23

    def delta(L):
        return potential(g + 1j * h * L[..., None, None] * v).imag / h

    lhs = np.mean(N * delta(M) - M * delta(N))
    beta = np.einsum("xyij,jxy->ixy", inv, np.array([N * d(i, M) - M * d(i, N) for i in idx]))
    Lie = sum(beta[i, ..., None, None] * d(i, g) for i in idx)
    D = np.stack([np.stack([d(i, beta[j]) for j in idx], axis=-1) for i in idx], axis=-2)
    Lie += D @ g + g @ D.swapaxes(-1, -2)
    rhs = np.mean(np.einsum("xyij,xyij->xy", p, Lie))
    return lhs, rhs


def check():
    rows = []
    for n in (12, 24, 48, 96, 192):
        lhs, rhs = test(n, 0.5)
        wrong, _ = test(n, 1 / 3)
        rows.append([n, lhs, rhs, abs(lhs - rhs), abs(wrong - rhs)])
    T = np.array(rows)
    np.savetxt(
        "bracket.csv",
        T,
        delimiter=",",
        comments="",
        fmt=["%d"] + ["%.11e"] * 4,
        header="n,bracket,shift,error,control",
    )
    print(
        "Three-metric test, 192 x 192: normalized bracket %.8f, shift %.8f, errors %.3e and %.3e."
        % tuple(T[-1, 1:])
    )
    assert np.min(T[:-1, 3] / T[1:, 3]) > 3.4 and T[-1, 3] < 0.001 and T[-1, 4] > 0.01
    # No expansion in metric amplitude. A symbolic check of the coefficient
    # equation restricted to arbitrary diagonal eigenvalues.
    x = sp.Matrix(sp.symbols("p:3"))
    B, u = sp.symbols("B u", nonzero=True)
    f = (x.dot(x) - u * sum(x) ** 2) / B
    v = sp.Matrix([sp.diff(f, z) for z in x])
    residual = B * (v - sp.ones(3, 1) * sum(v)) - 2 * x
    assert sp.solve(sp.diff(residual[0], x[1]), u) == [sp.Rational(1, 2)]
    assert residual.subs(u, sp.Rational(1, 2)).applyfunc(sp.simplify) == sp.zeros(3, 1)
    print("Trace coefficient 1/2 exact. Wrong-trace control does not converge to the shift.")


if __name__ == "__main__":
    check()
