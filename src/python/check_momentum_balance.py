"""Full three-dimensional constraints with nonzero mean scalar momentum flux.

All three spatial periods are 2*pi, g=1. Re-evaluate the constraints
directly after updating the three wave momenta and the trace branch.
"""

import numpy as np


def modes(f):
    return np.fft.fftn(f, axes=(0, 1, 2))


def samples(a):
    f = np.fft.ifftn(a, axes=(0, 1, 2))
    assert np.max(abs(f.imag)) < 1e-11
    return f.real


def grad(k, f):
    """Put the derivative index before any tensor indices."""
    return samples(1j*k.reshape(k.shape+(1,)*(f.ndim-3))*modes(f)[:, :, :, None])


def mean(a):
    return np.mean(a, axis=(0, 1, 2))


def contract(k, q, K, p, y):
    """Use both curvature and momentum equations with the physical metric."""
    inv = np.linalg.inv(q)
    r = np.sqrt(np.linalg.det(q))
    d = grad(k, q)
    G = np.einsum("...al,...ijl->...aij", inv,
                  d+d.swapaxes(-3, -2)-np.moveaxis(d, -3, -1))/2
    D = grad(k, G)
    Ric = (np.einsum("...aaij->...ij", D)-np.einsum("...jaia->...ij", D)
           + np.einsum("...aab,...bij->...ij", G, G)
           - np.einsum("...ajb,...bia->...ij", G, G))
    A = inv @ K
    tr = np.einsum("...ii->...", A)
    normal = (np.einsum("...ij,...ij->...", inv, Ric)+tr**2
              - np.einsum("...ij,...ji->...", A, A)
              - ((p/r)**2+np.einsum("...ij,...i,...j->...", inv, y, y))/2)
    B = A-tr[..., None, None]*np.eye(3)
    momentum = (np.einsum("...jji->...i", grad(k, B))
                + np.einsum("...jja,...ai->...i", G, B)
                - np.einsum("...aji,...ja->...i", G, B)
                + p[..., None]*y/(2*r[..., None]))
    return normal, momentum, r


def balance(n, eta, branch):
    grid = np.stack(np.meshgrid(*([2*np.pi*np.arange(n)/n]*3), indexing="ij"), axis=-1)
    k = np.stack(np.meshgrid(*([np.fft.fftfreq(n, 1/n)]*3), indexing="ij"), axis=-1)
    k2 = (k*k).sum(axis=-1)
    k2[0, 0, 0] = 1.
    P = np.sin(grid) @ np.array([0.35, 0.25, -0.4])
    Y = np.sin(grid)*np.array([0.6, -0.5, 0.45])
    j = mean(P[..., None]*Y)/2
    assert np.all(abs(j) > 0.02)
    a = np.array([0.5, 0.55, -0.6])
    pol = np.array([np.diag(np.roll([0., 1., -1.], i)) for i in range(3)])/np.sqrt(2)
    seed = np.eye(3)+eta*np.einsum("...i,ijk->...jk", a*np.cos(grid), pol)
    b0 = -4*j/a
    rate = branch*np.sqrt(1.5*(b0 @ b0/2+a @ a/8+mean(P**2+(Y*Y).sum(axis=-1))/2))
    b, T = b0.copy(), rate
    f, V = np.zeros_like(P), np.zeros_like(Y)
    for step in range(40):
        q = np.exp(2*f)[..., None, None]*seed
        dv = grad(k, V)
        L = (dv+dv.swapaxes(-1, -2)
             - 2/3*np.einsum("...ii->...", dv)[..., None, None]*np.eye(3))
        K = eta*(np.einsum("...i,ijk->...jk", b*np.sin(grid), pol)+T*q/3)+L
        C, M, r = contract(k, q, K, eta*P, eta*Y)
        error = max(abs(C).max(), abs(M).max())
        if error < 3e-13:
            break
        df = -modes(C)/(4*k2)
        m = modes(M)
        dV = (m-k*((m*k).sum(axis=-1)/(4*k2))[..., None])/k2[..., None]
        df[0, 0, 0], dV[0, 0, 0] = 0., 0.
        f += samples(df)
        V += samples(dV)
        # Invert the triangular leading derivative of the four means.
        db = -4*mean(r[..., None]*M)/(eta**2*a)
        T -= 3*(mean(r*C)/eta**2-b @ db)/(4*T)
        b += db
    assert error < 3e-13 and T*branch > 0
    diff = max(abs(b-b0).max(), abs(T-rate))
    print(f"n={n}, eta={eta}, branch={branch}, residual {error:.3g}, "
          f"root correction {diff:.3g}, iterations {step}")
    return diff


if __name__ == "__main__":
    for sign in (-1, 1):
        big, small = [balance(11, a, sign) for a in (0.08, 0.04)]
        assert small < 0.4*big < 0.01
