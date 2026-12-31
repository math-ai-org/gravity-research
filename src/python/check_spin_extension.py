"""Spin coordinates, the scalar probe and the reduced harmonic evolution."""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm, expm_frechet
from scipy.special import j0, j1

from spin_extension import (BASIS, ETA, decode, density, encode, hamiltonian,
                            lagrangian, momentum, rhs_1d, row_chart, velocity_matrix)


def chart():
    rng = np.random.default_rng(218)
    J = np.kron([[0, 1], [-1, 0]], np.eye(11))
    for n, frequency, coupling in [(8, 0.137, 0.7), (64, 2.5, -1.2)]:
        T = row_chart(n, frequency, coupling)
        np.testing.assert_allclose(2*n*(T.conj().T @ T).imag, J, atol=1e-14)
        z = 0.02*rng.normal(size=22)
        psi = encode(T, z)
        rho = np.outer(psi, psi.conj())
        np.testing.assert_allclose(decode(T, rho, n), z, atol=1e-13)
        # Check the pullback on two nonradial directions at a nonzero point.
        a, b = rng.normal(size=(2, 22))
        def derivative(v):
            return (encode(T, z+1e-6*v)-encode(T, z-1e-6*v))/2e-6
        assert abs(2*n*np.vdot(derivative(a), derivative(b)).imag-a @ J @ b) < 2e-8
    print("Row symplectic form and coherent inverse checked.")


def principal():
    rng = np.random.default_rng(219)
    a = 0.06*rng.normal(size=(32, 11))
    xi = rng.normal(size=(32, 4))
    v = rng.normal(size=(32, 11))
    d = rng.normal(size=(32, 4, 11))
    inv = np.linalg.inv(ETA+np.einsum("na,aij->nij", a[:, :10], BASIS))
    for g in (0.3, 1.1):
        p = momentum(a, d, g)
        energy, velocity = hamiltonian(a, p, d[:, 1:], g)
        np.testing.assert_allclose(velocity, d[:, 0], atol=2e-13)
        np.testing.assert_allclose(energy+lagrangian(a, d, g), (p*d[:, 0]).sum(axis=1), atol=2e-13)
        # A rank-one derivative tests the full spacetime principal symbol.
        wave = np.einsum("ni,nij,nj->n", xi, inv, xi)
        time = np.einsum("ni,nij,nj->n", v, velocity_matrix(a, g), v)
        L = lagrangian(a, xi[:, :, None]*v[:, None, :], g)
        np.testing.assert_allclose(2*L, wave*time/inv[:, 0, 0], rtol=1e-12, atol=1e-12)
    print("Legendre inversion and common characteristic cone on 64 inputs.")


def probe():
    """Measure all ten metric entries by scalar energy differences."""
    rng = np.random.default_rng(221)
    rows = 24
    x = rng.normal(size=(rows, 3, 3))
    q = 0.45*np.eye(3)+x @ x.swapaxes(-1, -2)/3
    lapse = rng.uniform(0.45, 1.65, rows)
    shift = rng.normal(scale=0.48, size=(rows, 3))
    metric = np.empty((rows, 4, 4))
    metric[:, 1:, 1:] = q
    metric[:, 0, 1:] = metric[:, 1:, 0] = np.einsum("nij,nj->ni", q, shift)
    metric[:, 0, 0] = (shift*metric[:, 0, 1:]).sum(axis=1)-lapse**2
    w = rng.normal(size=(rows, 11))
    w[:, :10] = np.einsum("nij,aij->na", metric-ETA, BASIS)
    p = rng.normal(scale=0.09, size=w.shape)
    d = rng.normal(scale=0.11, size=(rows, 3, 11))

    def energy(step):
        P, D = p.copy(), d.copy()
        P[:, -1] += step[0]
        D[:, :, -1] += step[1:]
        return hamiltonian(w, P, D, 0.8)[0]

    base = energy(np.zeros(4))
    units = np.eye(4)
    def second(v):
        return energy(v)+energy(-v)-2*base

    H = np.empty_like(metric)
    for i in range(4):
        H[:, i, i] = second(units[i])
        for j in range(i):
            a = second(units[i]+units[j])-H[:, i, i]-H[:, j, j]
            H[:, i, j] = H[:, j, i] = a/2
    A, D = H[:, 0, 0], H[:, 1:, 1:]
    N = (A*np.linalg.det(D))**0.25
    inferred = (N**2/A)[:, None, None]*np.linalg.inv(D)
    err = max(abs(N-lapse).max(), abs(inferred-q).max(), abs(H[:, 0, 1:]-shift).max())
    assert err < 1e-10
    print(f"Scalar Hamiltonian Hessian, 24 nonflat metrics, error {err:.3g}")


def graph():
    """Finite-amplitude heat chart with six constant metric coordinates."""
    nodes = np.indices((3, 3, 3)).reshape(3, -1).T
    axes = np.eye(3, dtype=int)
    dirs = np.array([axes[i]+s*axes[j] for i in range(3)
                     for j in range(i+1, 3) for s in (1, -1)])
    vectors = np.vstack((dirs, axes))
    bonds = []
    for v in vectors:
        dest = np.ravel_multi_index(((nodes+v) % 3).T, (3, 3, 3))
        diff = np.eye(27)-np.eye(27)[dest]
        bonds.append(diff.T @ diff)
    ix = np.triu_indices(3)
    moment = np.stack([np.outer(v, v)[ix] for v in dirs], axis=1)
    basis = np.array([a+a.T-np.diag(a.diagonal())
                      for a in np.eye(9).reshape(3, 3, 3, 3)[ix]])
    q = np.array([[1.2, 0.08, -0.06], [0.08, 0.89, 0.05], [-0.06, 0.05, 1.03]])
    inv = np.linalg.inv(q)
    c = np.linalg.solve(moment, (inv-0.25*np.eye(3))[ix])
    assert c.min() > 0
    background = 3**-4*(np.eye(27)-np.ones((27, 27))/27)
    L = 9*np.einsum("i,ijk->jk", np.r_[c, [0.25]*3], bonds)+background
    eps = 0.45/np.linalg.norm(L, 2)
    W = expm(-eps*L)
    C = W/W.trace()
    pairs = np.triu_indices(27, 1)

    def prob(a):
        return np.r_[2*a[pairs], 2*a.diagonal()-a.sum(axis=1)]

    def derivative(A):
        dc = np.linalg.solve(moment, (-inv @ A @ inv)[ix])
        dL = 9*np.einsum("i,ijk->jk", dc, bonds[:6])
        dW = expm_frechet(-eps*L, -eps*dL, compute_expm=False)
        return prob((dW-C*dW.trace())/W.trace())[:-1]

    P = np.stack([derivative(A) for A in basis], axis=1)
    pi = np.array([0.2, -0.1, 0.13, 0.07, -0.22, 0.3])
    unit = 1000
    theta = -P @ np.linalg.solve(P.T @ P, pi)/unit
    assert np.max(abs(theta)) < np.pi and prob(C).min() > 0
    amplitude = np.sqrt(prob(C))*np.exp(-1j*np.r_[theta, 0])
    E = np.eye(27)
    B = np.column_stack(((E[:, pairs[0]]+E[:, pairs[1]])/np.sqrt(2), E))
    state = B*amplitude
    spectrum, U = np.linalg.eigh(state @ state.conj().T)
    recovered = (U*np.log(spectrum[-1]/spectrum)) @ U.conj().T/eps
    weight = np.array([-recovered[0, np.ravel_multi_index(v % 3, (3,)*3)].real
                       for v in vectors])
    inverse = np.einsum("i,ij,ik->jk", (weight-3**-4/27)/9, vectors, vectors)
    phases = -np.angle(amplitude[:-1]*amplitude[-1].conj())
    np.testing.assert_allclose(inverse, inv, atol=1e-12)
    np.testing.assert_allclose(-unit*P.T @ phases, pi, atol=1e-12)
    print("Finite graph logarithm and six phase momenta checked on 27 sites.")


def resonance(g):
    """Extract the resonant source by varying the action, without an
    on-shell self-coupling coefficient in the Lagrangian.
    """
    a, b = np.array([8., 8, 0, 0]), np.array([2., -2, 0, 0])
    D, P = a+b, np.array([-5., -3, -4, 0])
    S = D+P
    h = -g*g*(np.outer(a, b)+np.outer(b, a))/(D @ ETA @ D)
    z, e = np.eye(4)[3], np.array([0., 4/5, -3/5, 0.])
    wave = 2*(np.outer(z, z)-np.outer(e, e))
    test = np.outer(z, z)-ETA/2
    ds = [p[:, None, None]*m for p, m in zip((D, P, -S), (h, wave, test))]
    zero = np.zeros(4)
    eps = 1e-18
    vertex = 0.
    # Two derivatives on plane waves give i² = -1. Cycle the undifferentiated leg.
    for i, leg in enumerate((h, wave, test)):
        metric = ETA+1j*eps*leg
        u, v = ds[(i+1) % 3], ds[(i+2) % 3]
        value = (density(metric, u+v, zero, g) - density(metric, u, zero, g)
                 - density(metric, v, zero, g))
        vertex -= value.imag/eps
    # Mixed second variation of sqrt(-det g) g^{-1} in the matter term.
    A, B = ETA @ wave, ETA @ test
    volume = np.trace(A)*np.trace(B)/4-np.trace(A @ B)/2
    inverse = (volume*np.eye(4) - np.trace(A)*B/2 - np.trace(B)*A/2 + A @ B+B @ A) @ ETA
    matter = (a @ inverse @ b)/2
    np.testing.assert_allclose([vertex, matter], [-172/25, 272/25], rtol=1e-12)
    vertex += matter
    normalized = -vertex*(2*g*g)/(g*g)
    print(f"Spin action, g={g}, action vertex in units of g²U:", normalized)
    assert abs(normalized+8) < 1e-11


def gowdy(tau, x, g):
    """Polarized Gowdy metric with a massless scalar in harmonic time."""
    t = np.exp(tau)
    a, b = 0.55, 0.28
    c = a*a + 2*g*g*b*b
    R, Rt = j0(t), -j1(t)
    F, Ft, Fx = R*np.cos(x), Rt*np.cos(x), -R*np.sin(x)
    mean = t*t*(R*R+Rt*Rt)/2 + t*R*Rt/2
    lam = c*(mean+t*R*Rt*np.cos(2*x)/2)
    lt, lx = c*t*(Ft**2+Fx**2), 2*c*t*Ft*Fx
    A = np.exp(lam/2)/np.sqrt(t)
    entries = np.stack((-t*t*A, A, t*np.exp(a*F), t*np.exp(-a*F)), axis=1)
    dt = np.stack((lt*t/2+1.5, lt*t/2-0.5, 1+t*a*Ft, 1-t*a*Ft), axis=1)
    dx = np.stack((lx/2, lx/2, a*Fx, -a*Fx), axis=1)
    def pack(v, scalar):
        return np.column_stack((v @ np.diagonal(BASIS, axis1=1, axis2=2).T, scalar))
    w = pack(entries-np.diag(ETA), b*F)
    d = np.zeros((len(x), 4, 11))
    d[:, 0], d[:, 1] = pack(entries*dt, b*t*Ft), pack(entries*dx, b*Fx)
    return np.stack((w, momentum(w, d, g)))


def evolve(cutoff, points):
    x = 2*np.pi*np.arange(points)/points
    g = 0.8
    initial = gowdy(0, x, g)
    end = 0.13
    def flow(_, y):
        a, p = y.reshape(initial.shape)
        return np.stack(rhs_1d(a, p, g, cutoff)[:2]).ravel()
    sol = solve_ivp(flow, (0, end), initial.ravel(), method="DOP853", rtol=3e-11, atol=1e-12)
    assert sol.success
    final = sol.y[:, -1].reshape(initial.shape)
    err = np.max(abs(final-gowdy(end, x, g)))
    drift = abs(rhs_1d(*initial, g, cutoff)[2]-rhs_1d(*final, g, cutoff)[2])
    print(f"Gowdy scalar, cutoff {cutoff}, samples {points}, error {err:.3g}, energy drift {drift:.3g}")
    assert drift < 1e-10
    return err


if __name__ == "__main__":
    chart()
    principal()
    probe()
    graph()
    for coupling in (0.3, 1.0, -1.7):
        resonance(coupling)
    errors = [evolve(n, 8*n+1) for n in (3, 5, 8)]
    assert errors[0] > errors[1] > errors[2] and errors[2] < 1e-7
