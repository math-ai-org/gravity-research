"""Complete edge tensor and the local symplectic chart. hbar=1."""
import numpy as np
from scipy.linalg import expm, expm_frechet
from itertools import combinations


def check():
    rng = np.random.default_rng(1214)
    for n in (4, 6, 9):
        E = np.eye(n)
        pairs = list(combinations(range(n), 2))
        b = np.column_stack([(E[i] + E[j]) / np.sqrt(2) for i, j in pairs] + list(E))
        J = np.stack([np.outer(E[i] - E[j], E[i] - E[j]) for i, j in pairs])
        m = len(J)
        w = rng.uniform(0.2, 1.0, m)
        K = w @ J.reshape(m, -1)
        K = K.reshape(n, n)
        scale = 0.31 / np.linalg.norm(K, 2)
        W = expm(-scale * K)
        assert np.min(np.diag(W)) > 0.5

        def to_weights(C):
            return np.r_[[2 * C[i, j] for i, j in pairs], 2 * C.diagonal() - C.sum(1)]

        p = to_weights(W / W.trace())
        assert abs(sum(p) - 1) < 1e-12 and min(p) > 0
        theta = np.r_[rng.normal(size=len(p) - 1), 0.0]
        psi = b * (np.sqrt(p) * np.exp(-1j * theta))
        C = psi @ psi.conj().T
        assert np.linalg.norm(C - W / W.trace()) < 1e-12
        s, V = np.linalg.eigh(C)
        K2 = (V * np.log(s[-1] / s)) @ V.conj().T / scale
        assert np.linalg.norm(K - K2) < 1.0e-11
        jac = []
        for l in J:
            dW = expm_frechet(-scale * K, -scale * l, compute_expm=False)
            jac.append(to_weights((dW - W * dW.trace() / W.trace()) / W.trace())[:-1])
        jac += [to_weights(np.diag(v - E[-1]))[:-1] for v in E[:-1]]
        T = np.array(jac).T
        assert np.linalg.matrix_rank(T) == len(p) - 1
        # Cartesian variations of (q,Pi) to (p,theta).
        # The Hessian of p drops out of the alternating form by symmetry.
        P = -T.T @ theta[:-1]
        assert np.linalg.norm(np.linalg.solve(T.T, -P) - theta[:-1]) < 1e-11
        a, c, h, k = rng.normal(size=(4, len(p) - 1))

        def tangent(a, h):
            return psi * (
                0.5 * np.r_[T @ a, -sum(T @ a)] / p + 1j * np.r_[np.linalg.solve(T.T, h), 0]
            )

        assert abs(2 * np.vdot(tangent(a, h), tangent(c, k)).imag - (a @ k - c @ h)) < 1e-10
        # Nontrivial cross-label unitary coherently couples two tag amplitudes.
        z = np.sqrt(p) * np.exp(-1j * theta)
        R = np.eye(len(z))
        r = 0.1
        R[:2, :2] = [[np.cos(r), np.sin(r)], [-np.sin(r), np.cos(r)]]
        assert abs(abs((R @ z)[0]) ** 2 - p[0]) > 1e-6
        print(
            "n=%d: complete graph with %d weights, chart rank %d. Kernel and phase pairing passed."
            % (n, m, len(p) - 1)
        )
    # Six directions span all symmetric 3x3 tensors near the identity.
    v = np.array([E[i, :3] + s * E[j, :3] for i, j in combinations(range(3), 2) for s in (1, -1)])
    mat = np.einsum("ai,aj->aij", v, v)
    assert np.linalg.matrix_rank(mat.reshape(6, 9)) == 6 and np.allclose(mat.sum(0) / 4, np.eye(3))
    print("Six positive direction coefficients at I span all six metric variations.")


if __name__ == "__main__":
    check()
