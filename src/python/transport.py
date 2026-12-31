"""Construct a variable metric from six edge weights. Probe via a canonical
scalar instead of defining the answer from the continuum Lie derivative.
Include a dense tail. Periodic in all directions, a cubic grid."""
import numpy as np
from itertools import combinations

axes = list(combinations(range(3), 2))
directions = [
    np.eye(3, dtype=int)[i] + s * np.eye(3, dtype=int)[j] for i, j in axes for s in (1, -1)
]


def check():
    # Exact finite pair, independent of all coordinates.
    rng = np.random.default_rng(31)
    n = 11
    r = np.exp(0.4 * rng.normal(size=n))
    N, M, phi, p = rng.normal(size=(4, n))
    W = rng.random((n, n))
    W += W.T

    def V(N):
        J = W * np.sqrt(np.outer(r, r)) * (N[:, None] + N) / 2
        return np.diag(J.sum(1)) - J

    A = (M / r)[:, None] * V(N) - (N / r)[:, None] * V(M)
    B = 0.5 * W * np.sqrt(r[None, :] / r[:, None]) * (N[:, None] * M - M[:, None] * N)
    B -= np.diag(B.sum(1))
    assert np.linalg.norm(A - B) < 5e-13
    assert abs((V(N) @ phi) @ (M * p / r) - (N * p / r) @ (V(M) @ phi) - p @ B @ phi) < 1e-11
    print("Scalar lapse bracket on 11 irregular labels matches the edge displacement.")
    rows = []
    for n in (9, 15, 25, 41):
        a = 2 * np.pi / n
        x, y, z = np.indices((n,) * 3) * a
        f = np.sin(x) + np.cos(y) + np.sin(z)
        df = np.array([np.cos(x), -np.sin(y), np.cos(z)])
        N = 1 + 0.2 * np.sin(x)
        M = np.sin(y) + 0.1 * np.cos(z)
        b = np.array([-0.2 * M * np.cos(x), N * np.cos(y), -0.1 * N * np.sin(z)])

        def weight(k, v, h):
            return (
                3 / 16
                + 0.04 * np.cos(x + h * v[0] + (k + 1) * 0.7)
                + 0.025 * np.sin(y + h * v[1] + z + h * v[2])
            )

        Q = np.eye(3) * 0.25 + np.einsum(
            "k...,ki,kj->...ij",
            np.array([weight(k, v, 0) for k, v in enumerate(directions)]),
            directions,
            directions,
        )
        r = 1 / np.sqrt(np.linalg.det(Q))
        gam = np.zeros_like(f)
        shift = gam.copy()
        for k, v in enumerate(directions + list(np.eye(3, dtype=int))):
            for s in (1, -1):

                def near(g):
                    return np.roll(g, -s * v, (0, 1, 2))

                w = weight(k, v, s * a / 2) if k < 6 else 0.25
                gam += 0.5 * w * ((near(f) - f) / a) ** 2
                shift += (
                    0.5
                    * w
                    * np.sqrt(near(r) / r)
                    * (N * near(M) - M * near(N))
                    * (near(f) - f)
                    / a**2
                )
        # All-pair residual edge weight a^4/(number of labels).
        gam += 0.5 * a**4 * (np.mean(f * f) - 2 * f * f.mean() + f * f)
        shift += (
            0.5
            * a**4
            / np.sqrt(r)
            * (
                N * ((np.sqrt(r) * M * f).mean() - f * (np.sqrt(r) * M).mean())
                - M * ((np.sqrt(r) * N * f).mean() - f * (np.sqrt(r) * N).mean())
            )
        )

        def err(a, b):
            return np.sqrt(np.mean((a - b) ** 2))

        rows.append(
            [
                n,
                err(gam, np.einsum("i...,...ij,j...->...", df, Q, df)),
                err(shift, np.einsum("i...,...ij,j...->...", b, Q, df)),
            ]
        )
    np.savetxt(
        "transport.csv",
        rows,
        delimiter=",",
        comments="",
        header="n,metric,shift",
        fmt=["%d", "%.8e", "%.8e"],
    )
    assert np.all(np.array(rows[-1][1:]) < 0.015)
    print(
        "Three-dimensional metric and scalar shift, RMS errors at 41^3: %.4g and %.4g."
        % tuple(rows[-1][1:])
    )


if __name__ == "__main__":
    check()
