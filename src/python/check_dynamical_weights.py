"""Fields on a grid with dynamical weights and no curvature term (lattice note, Section 2).

The effective action per field is -1/2 sum E1(eps*lambda) over the spectrum of
the weighted graph Laplacian. The metrics have unit determinant, so every
vertex keeps its volume. Transverse momenta are integrated.
"""

import numpy as np
from scipy.integrate import quad
from scipy.special import erfc, exp1


def spectrum(link, potential, n):
    x = np.arange(n)/n
    c = link(x+.5/n)*n*n
    i = np.arange(n)
    j = (i+1) % n
    L = np.diag(c+np.roll(c, 1)+potential(x))
    L[i, j] -= c
    L[j, i] -= c
    return np.linalg.eigvalsh(L)


def nodes(eps, m):
    t, w = np.polynomial.legendre.leggauss(m)
    top = np.sqrt(34/eps)
    return top*(t+1)/2, top*w/2


def scalar(h, eps, n):
    """Metric diag(exp 3u, exp -u, exp -u, exp -u), u = h cos(2 pi x)."""
    total = 0
    for k, w in zip(*nodes(eps, 60)):
        lam = spectrum(lambda x: np.exp(-3*h*np.cos(2*np.pi*x)),
                       lambda x: np.exp(h*np.cos(2*np.pi*x))*k*k, n)
        total += w*k*k/(2*np.pi**2)*np.sum(exp1(eps*lam))
    return -total/2


def tensor(h, eps, n):
    """Metric diag(1, exp v, exp -v, 1), v = h cos(2 pi x)."""
    total = 0
    k, w = nodes(eps, 22)
    for a, wa in zip(k, w):
        for b, wb in zip(k, w):
            v = lambda x: h*np.cos(2*np.pi*x)
            lam = spectrum(np.ones_like, lambda x: np.exp(-v(x))*a*a+np.exp(v(x))*b*b, n)
            y = eps*lam
            # E1 integrated over the remaining transverse momentum.
            last = np.sqrt(lam/np.pi)*(np.exp(-y)/np.sqrt(y)-np.sqrt(np.pi)*erfc(np.sqrt(y)))
            total += wa*wb/np.pi**2*np.sum(last)
    return -total/2


def check_modes(h=.05):
    x = np.arange(2048)/2048
    q2 = 4*np.pi**2
    slope = (2*np.pi*h*np.sin(2*np.pi*x))**2
    curvature = {scalar: np.mean(1.5*slope*np.exp(-3*h*np.cos(2*np.pi*x))),
                 tensor: -np.mean(slope)/2}
    # The next heat coefficient, C^2/120+R^2/72, predicts the logarithm.
    for action, sizes, log in ((tensor, (64, 96, 128), -q2/10), (scalar, (96, 192, 384), q2/2)):
        cutoffs = np.array([4e-3, 2e-3, 1e-3])
        errors = []
        for eps, n in zip(cutoffs, sizes):
            B = 1/(192*np.pi**2*eps)
            a, b = ((action(h, eps, n)-action(0, eps, n))/(-B*curvature[action]) for n in (n, 2*n))
            errors.append((4*b-a)/3-1)  # remove the leading grid error
        rate = np.diff(errors/cutoffs)/np.log(2)
        assert abs(errors[2]) < .07 and np.allclose(rate, log, rtol=.06), (errors, rate, log)
        print(f"Induced curvature term, {action.__name__} mode: errors",
              *(f"{e:.4f}" for e in errors), "log rates", *(f"{r:.2f}" for r in rate),
              f"expected {log:.2f}")


def check_hyperbolic():
    """Radius of hyperbolic space times a circle, at fixed volume.

    The scalar winds the circle with slope c. The heat kernel is exact.
    The Einstein equations R_ab = psi_a psi_b + f g_ab require c^2 r^2 = 2.
    """
    errors = []
    for eps in (1e-2, 1e-3, 1e-4):
        B = 1/(192*np.pi**2*eps)
        force = quad(lambda s: np.exp(-s)/s**2, eps, np.inf, limit=400)[0]/(16*np.pi**2)
        errors.append(2-force/(6*B))
        assert abs(errors[-1]/(eps*np.log(1/eps))-2) < .25
    assert errors[2] < 2e-3
    print("Stationary winding, c^2 r^2 - 2:", *(f"{-e:.1e}" for e in errors))


def grid_variation(q, dq, axial, eps, n):
    """Vacuum part of the first variation for a constant inverse metric diag(q).

    The edges are e_i+e_j and e_i-e_j, plus a share of axial edges. The second
    moment is diag(q) for every share.
    """
    c = np.cos(2*np.pi*np.arange(n)/n)
    cos = np.ix_(c, c, c, c)

    def laplacian(q):
        face = sum(((q[i]+q[j])/4-sum(q)/12)*4*(1-cos[i]*cos[j])
                   for i in range(4) for j in range(i))
        return n*n*((1-axial)*face+axial*sum(2*q[i]*(1-cos[i]) for i in range(4)))

    lam, change = laplacian(q), laplacian(dq)
    zero = lam < 1e-9*n*n
    return np.sum(np.exp(-eps*lam)*change/np.where(zero, 1, lam))/2, np.sum(zero)


def check_directions(eps=.05, t=.35):
    """The directions have to generate the grid (lattice note, Theorem 2.1)."""
    q = np.exp([t, -t, 0, 0])
    dq = q*[1, -1, 0, 0]
    k = np.ix_(*[(2*np.pi*np.arange(-8, 9))**2]*4)
    lam = sum(a*b for a, b in zip(q, k))
    change = sum(a*b for a, b in zip(dq, k))
    exact = np.sum(np.exp(-eps*lam)*change/np.where(lam > 0, lam, 1))/2
    for axial, limit in ((0, 2), (.25, 1)):
        ratios = []
        for n in (16, 32):
            value, zero = grid_variation(q, dq, axial, eps, n)
            assert zero == limit  # one zero mode per connected component
            ratios.append(value/exact)
        assert abs((4*ratios[1]-ratios[0])/3-limit) < 1e-3
        print(f"Axial share {axial}: {limit} component(s), grid over continuum variation",
              *(f"{r:.5f}" for r in ratios))


if __name__ == "__main__":
    check_directions()
    check_modes()
    check_hyperbolic()
