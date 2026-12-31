"""Joint squeezing of ADM constraints and clock rates (Appendix J.3).

The comparison solution is the inhomogeneous Gowdy scalar solution in the
harmonic Hamiltonian of the paper. Pulses at several times are pulled back to
the initial data with the tangent flow at a finite cutoff. A single Gaussian
state then suppresses their Fisher information.
"""

from concurrent.futures import ProcessPoolExecutor

import numpy as np

from check_spin_extension import gowdy
from spin_extension import BASIS, ETA, hamiltonian, lagrangian

G = .8
EPS = 1e-18


def taper(k, cutoff):
    u = np.clip(abs(k)/cutoff-1, 0, 1)
    out = (u == 0).astype(float)
    mid = (0 < u) & (u < 1)
    out[mid] = 1/(1+np.exp(np.clip(1/(1-u[mid])-1/u[mid], -500, 500)))
    return out


class Modes:
    """Orthonormal real modes below twice the cutoff, for the mean integral."""

    def __init__(self, cutoff, points):
        x = 2*np.pi*np.arange(points)/points
        self.x, self.n = x, points
        ks = np.arange(1, 2*cutoff)
        c, s = np.cos(np.outer(x, ks)), np.sin(np.outer(x, ks))
        self.E = np.sqrt(2)*np.hstack((np.full((points, 1), 1/np.sqrt(2)), c, s))
        chi = taper(np.r_[0, ks, ks], cutoff)
        self.F = self.E*chi
        self.D = np.sqrt(2)*np.hstack((np.zeros((points, 1)), -s*ks, c*ks))*chi
        k = np.fft.fftfreq(points, 1/points)
        self.wave = 1j*k

    def d(self, f):
        """Spectral derivative along the first axis, complex step safe."""
        k = self.wave.reshape((-1,)+(1,)*(f.ndim-1))
        part = lambda g: np.fft.ifft(np.fft.fft(g, axis=0)*k, axis=0).real
        return part(f.real)+1j*part(f.imag) if np.iscomplexobj(f) else part(f)


def gradient(a, b, s):
    """Velocity and the field and slope derivatives of the energy."""
    space = np.zeros((*a.shape[:-1], 3, 11))
    space[..., 0, :] = s
    v = hamiltonian(a, b, space, G)[1]
    d = np.concatenate((v[..., None, :], space), axis=-2)
    La, Ls = np.empty_like(a), np.empty_like(a)
    for j, unit in enumerate(np.eye(11)):
        La[..., j] = lagrangian(a+1j*EPS*unit, d, G).imag/EPS
        Ls[..., j] = lagrangian(a, d+1j*EPS*np.eye(4)[:, 1:2]*unit, G).imag/EPS
    return np.concatenate((-La, v, -Ls), axis=-1)


def flow(m, Z, tangent=True):
    """Finite Hamiltonian flow and its derivative in the modes."""
    r = m.E.shape[1]
    w, b = Z.reshape(2, r, 11)
    u = np.concatenate((m.F@w, m.F@b, m.D@w), axis=1)
    g = gradient(u[:, :11], u[:, 11:22], u[:, 22:])
    rows = (m.F, m.F, m.D)
    grad = [rows[i].T@g[:, 11*i:11*i+11]/m.n for i in range(3)]
    dw, db = grad[1], -(grad[0]+grad[2])
    if not tangent:
        return np.stack((dw, db)).ravel(), None
    h = 2e-5
    steps = h*np.eye(33)[:, None]
    up, down = u+steps, u-steps
    parts = lambda t: gradient(t[..., :11], t[..., 11:22], t[..., 22:])
    J = np.moveaxis((parts(up)-parts(down))/(2*h), 0, -1)     # point, output, input
    J = (J+J.swapaxes(1, 2))/2
    hess = np.zeros((2, r, 11, 2, r, 11))
    slot = (0, 1, 0)
    for i in range(3):
        for j in range(3):
            block = J[:, 11*i:11*i+11, 11*j:11*j+11]
            hess[slot[i], :, :, slot[j]] += np.einsum(
                "xm,xab,xk->makb", rows[i], block, rows[j], optimize=True)/m.n
    size = 11*r
    H = hess.reshape(2*size, 2*size)
    return np.stack((dw, db)).ravel(), np.concatenate((H[size:], -H[:size]))


def constraints(m, w, b):
    """Normal and spatial densities, from the symbol's own canonical pairs."""
    g = ETA+np.einsum("...a,aij->...ij", w[..., :10], BASIS)
    raw = np.einsum("...a,aij->...ij", b[..., :10], BASIS)
    q = g[..., 1:, 1:]
    iq = np.linalg.inv(q)
    r = np.sqrt(np.linalg.det(q))
    shift = np.einsum("...ij,...j->...i", iq, g[..., 0, 1:])
    N = np.sqrt(np.einsum("...i,...i->...", shift, g[..., 0, 1:])-g[..., 0, 0])
    A = np.concatenate((shift[..., None, :], np.broadcast_to(np.eye(3), q.shape)), axis=-2)
    B = 1/(2*G*G)
    pi = A.swapaxes(-1, -2)@raw@A
    pi = pi+(B*r*m.d(shift)[..., 0]/(2*N))[..., None, None]*iq
    p, phi = b[..., 10], m.d(w[..., 10])
    # Only the first direction carries derivatives.
    dq = np.zeros((*q.shape, 3), q.dtype)
    dq[..., 0] = m.d(q)
    low = (np.einsum("...ilj->...lij", dq)+np.einsum("...jli->...lij", dq)
           - np.einsum("...ijl->...lij", dq))/2
    Gam = np.einsum("...kl,...lij->...kij", iq, low)
    dG = m.d(Gam)
    ric = dG[..., 0, :, :].copy()
    tr = np.einsum("...kik->...i", dG)
    ric[..., 0, :] -= tr
    ric += np.einsum("...kkl,...lij->...ij", Gam, Gam)-np.einsum("...kjl,...lik->...ij", Gam, Gam)
    ric = (ric+ric.swapaxes(-1, -2))/2
    mixed = pi@q
    t = np.einsum("...ii->...", mixed)
    normal = ((np.einsum("...ij,...ji->...", mixed, mixed)-t*t/2)/(B*r)
              - B*r*np.einsum("...ij,...ij->...", iq, ric)
              + p*p/(2*r)+r*iq[..., 0, 0]*phi*phi/2)
    div = m.d(pi[..., :, 0])+np.einsum("...jkl,...kl->...j", Gam, pi)
    spatial = -2*np.einsum("...ij,...j->...i", q, div)
    spatial[..., 0] += p*phi
    return np.concatenate((normal[..., None], spatial), axis=-1)


def clock_momenta(m, w, b):
    """Cotangent lift to lapse and shift, followed by subtraction of delta W."""
    g = ETA+np.einsum("...a,aij->...ij", w[..., :10], BASIS)
    raw = np.einsum("...a,aij->...ij", b[..., :10], BASIS)
    q, low = g[..., 1:, 1:], g[..., 0, 1:]
    r = np.sqrt(np.linalg.det(q))
    beta = np.einsum("...ij,...j->...i", np.linalg.inv(q), low)
    N = np.sqrt(np.sum(low*beta, axis=-1)-g[..., 0, 0])
    B = 1/(2*G*G)
    lapse = -2*N*raw[..., 0, 0]-B*r*m.d(beta)[..., 0]/N**2
    shift = 2*np.einsum("...ij,...j->...i", g[..., 1:, :], raw[..., 0, :])
    shift[..., 0] -= B*m.d(r/N)
    return np.concatenate((lapse[..., None], shift), axis=-1)


def pulses(m, Z, order=6, top=10, density=constraints):
    """Gradients against a Fourier basis orthonormal in H^order."""
    r = m.E.shape[1]
    w, b = Z.reshape(2, r, 11)
    a, c = m.F@w, m.F@b
    unit = np.eye(11)
    dw = np.einsum("xm,ab->xmab", m.F, unit).reshape(m.n, -1, 11)
    zero = np.zeros_like(dw)
    move_w, move_b = np.hstack((dw, zero)), np.hstack((zero, dw))
    shape = (m.n, 1, 11)
    dC = density(m, a.reshape(shape)+1j*EPS*move_w, c.reshape(shape)+1j*EPS*move_b).imag/EPS
    ks = np.arange(1, top+1)
    weight = (1+ks**2.)**(-order/2)*np.sqrt(2)
    y = np.hstack((np.ones((m.n, 1)), np.cos(np.outer(m.x, ks))*weight,
                   np.sin(np.outer(m.x, ks))*weight))
    size = np.abs(np.einsum("xk,xi->ki", y, density(m, a, c))/m.n).max()
    return np.einsum("xk,xji->jki", y, dC).reshape(len(Z), -1)/m.n, size


def clock_rates(m, Z, velocity, tangent, step=2e-5):
    """Gradient of -DG X_K, formed before imposing any constraints."""
    def grad(z):
        return pulses(m, z, density=clock_momenta)[0]
    # Differentiate both factors, including the moving clock covector.
    dG = grad(Z)
    change = (grad(Z+step*velocity)-grad(Z-step*velocity))/(2*step)
    return -tangent.T@dG-change


def power(M, f):
    w, U = np.linalg.eigh(M)
    return (U*f(np.maximum(w, 0)))@U.T


def squeeze(L, delta):
    """Pure covariance adapted to the columns of L, for [R, R] = i Omega."""
    n = len(L)//2
    O = np.kron([[0, 1], [-1, 0]], np.eye(n))
    A = L@L.T+delta*np.eye(2*n)
    h, inv = power(A, np.sqrt), power(A, lambda w: 1/np.sqrt(w))
    S = h@O@h
    V = inv@power(S.T@S, np.sqrt)@inv/2
    return V, abs(V@O@V-O/4).max()/abs(V).max()


def information(L, V):
    return 4*np.einsum("ij,ik,kj->", L, V, L)


def best_covariance(L):
    # Reject trial regularizations that lose purity to roundoff.
    trials = [V for d in (1e-7, 1e-9, 1e-11, 1e-13)
              for V, err in [squeeze(L, d)] if err < 1e-6]
    return min(trials, key=lambda V: information(L, V))


def check_flat():
    """A single lapse mode distinguishes the two probes even at zero lambda."""
    m = Modes(3, 25)
    Z = np.zeros(22*m.E.shape[1])
    C = pulses(m, Z)[0]
    L = pulses(m, Z, density=clock_momenta)[0]
    P = clock_rates(m, Z, *flow(m, Z))
    # f = sqrt(2) cos(x)/8, so -grad f = sqrt(2) sin(x) e_1/8.
    c, p = C[:, ::4], P[:, ::4]
    shift = L[:, 1::4]
    sine = (shift.shape[1]+1)//2
    assert np.linalg.norm(p[:, 1]-c[:, 1]-shift[:, sine]) < 1e-8
    residual = (4+(1/(2*G*G))**2)/64
    for delta in (1e-6, 1e-10):
        V, err = squeeze(c, delta)
        assert err < 1e-6
        assert abs(4*p[:, 1]@V@p[:, 1]-c[:, 1]@V@c[:, 1]-residual) < 1e-8
    V, err = squeeze(np.hstack((c, p)), 1e-10)
    joint = max(4*v@V@v for v in (c[:, 1], p[:, 1]))
    assert err < 1e-6 and joint < 1e-5
    print(f"Flat mode: residual {residual:.8f}, maximum after joint squeezing {joint:.1e}")


def run(job):
    cutoff, violate = job
    m = Modes(cutoff, 8*cutoff+1)
    start = gowdy(0, m.x, G)
    if violate:
        start[1, :, 10] += .3*np.sin(m.x)       # keeps the harmonic gauge
    Z = np.stack([m.E.T@f/m.n for f in start]).ravel()
    Phi = np.eye(len(Z))
    C, P, sizes, extra = [], [], [], []
    dt, steps = .02, (0, 5, 10)
    for i in range(steps[-1]+1):
        k1, a1 = flow(m, Z)
        if i in steps or i in (2, 8):
            g, size = pulses(m, Z)
            adm = Phi.T@g
            rate = Phi.T@clock_rates(m, Z, k1, a1)
            if i in steps:
                C.append(adm)
                P.append(rate)
                sizes.append(size)
            else:
                # Keep these times out of the covariance fit.
                extra.append(np.hstack((adm, rate)))
        if i == steps[-1] or violate:
            break
        k2, a2 = flow(m, Z+dt/2*k1)
        k3, a3 = flow(m, Z+dt/2*k2)
        k4, a4 = flow(m, Z+dt*k3)
        p1 = a1@Phi
        p2 = a2@(Phi+dt/2*p1)
        p3 = a3@(Phi+dt/2*p2)
        p4 = a4@(Phi+dt*p3)
        Z = Z+dt/6*(k1+2*k2+2*k3+k4)
        Phi = Phi+dt/6*(p1+2*p2+2*p3+p4)
    n = len(Z)//2
    O = np.kron([[0, 1], [-1, 0]], np.eye(n))
    defect = abs(Phi.T@O@Phi-O).max()
    L = [np.hstack(pair) for pair in zip(C, P)]
    joint = np.hstack(L)
    bound = 2*np.linalg.svd(joint.T@O@joint, compute_uv=False).sum()
    V = best_covariance(joint)
    def worst(gradients):
        return 4*np.linalg.eigvalsh(gradients.T@V@gradients)[-1]
    adm, rates = np.hstack(C), np.hstack(P)
    return dict(cutoff=cutoff, violate=violate, constraint=max(sizes), symplectic=defect,
                vacuum=2*np.sum(joint**2), bound=bound, state=information(joint, V),
                adm=information(adm, V), rates=information(rates, V),
                worst=[worst(l) for l in L], held_out=[worst(l) for l in extra],
                separate=information(rates, best_covariance(adm)) if not violate else None)


def check_generator(points=65):
    """At vanishing clock momenta the harmonic energy is N H + beta^i H_i.

    The data violate the constraints. Lapse and shift are varied at fixed
    geometry and matter, so the pulses follow from the time generator alone.
    """
    m = Modes(8, points)
    w0, b0 = gowdy(0, m.x, G)
    b0[:, 10] += .3*np.sin(m.x)
    g0 = ETA+np.einsum("xa,aij->xij", w0[:, :10], BASIS)
    raw0 = np.einsum("xa,aij->xij", b0[:, :10], BASIS)
    q, pi = g0[:, 1:, 1:], raw0[:, 1:, 1:]                # zero initial shift
    pi = pi+.1*np.sin(m.x)[:, None, None]*np.array([[1, .5, 0], [.5, 0, .3], [0, .3, -1]])
    iq, r, B = np.linalg.inv(q), np.sqrt(np.linalg.det(q)), 1/(2*G*G)
    c, s = np.cos(m.x), np.sin(m.x)
    worst = 0
    for N, beta in ((1+0*c, 0*np.array([c, s, c])), (1.2+.2*c, np.array([.1*s, .05*c, .1+.05*s]))):
        beta = beta.T
        low = np.einsum("xij,xj->xi", q, beta)
        g = np.zeros((points, 4, 4))
        g[:, 1:, 1:], g[:, 0, 1:], g[:, 1:, 0] = q, low, low
        g[:, 0, 0] = np.sum(low*beta, axis=1)-N*N
        # Momenta of the boundary functional. The clock slots carry nothing else.
        div = m.d(beta)[:, 0]
        raw = np.zeros_like(g)
        raw[:, 0, 0] = -B*r*div/(2*N**3)
        slope = np.zeros_like(beta)
        slope[:, 0] = B*m.d(r/N)
        mix = np.einsum("xij,xj->xi", iq, slope/2-low*raw[:, :1, 0])
        raw[:, 0, 1:] = raw[:, 1:, 0] = mix
        cross = beta[:, :, None]*mix[:, None]
        raw[:, 1:, 1:] = (pi-(B*r*div/(2*N))[:, None, None]*iq-cross-cross.swapaxes(1, 2)
                          - beta[:, :, None]*beta[:, None]*raw[:, :1, :1])
        w = np.column_stack((np.einsum("xij,aij->xa", g-ETA, BASIS), w0[:, 10]))
        b = np.column_stack((np.einsum("xij,aij->xa", raw, BASIS), b0[:, 10]))
        space = np.zeros((points, 3, 11))
        space[:, 0] = m.d(w)
        C = constraints(m, w, b)
        energy = np.mean(hamiltonian(w, b, space, G)[0])
        value = np.mean(N*C[:, 0]+np.sum(beta*C[:, 1:], axis=1))
        assert abs(C).max() > .1
        assert abs(clock_momenta(m, w, b)).max() < 1e-10
        worst = max(worst, abs(energy-value))
    print(f"Time generator at zero clock momentum against the constraints: {worst:.1e}")
    assert worst < 1e-10


def check_copies(top=80, ratio=.9):
    """A clock and its exact Heisenberg rate on J three-level rows.

    The entangled state is a truncated two-mode squeezed state, written in the
    symmetric subspace with n1 and n2 excited copies. No limit is taken.
    """
    c = np.zeros((top+2, top+2))
    np.fill_diagonal(c[:top, :top], ratio**np.arange(top))
    c /= np.linalg.norm(c)
    n1, n2 = np.indices(c.shape)
    limit = 4*(1-ratio)/(1+ratio)
    errors = []
    for J in (400, 1600, 6400):
        def raised(v, axis):
            n = (n1, n2)[axis]
            up = v*np.sqrt(np.maximum(J-n1-n2, 0)*(n+1)/J)
            return np.roll(up, 1, axis)
        def lowered(v, axis):
            n = (n1, n2)[axis]
            return np.roll(v*np.sqrt(n*(J-n1-n2+1)/J), -1, axis)
        energy = n1-n2
        def clock(v):
            return (raised(v, 0)+lowered(v, 0)-raised(v, 1)-lowered(v, 1))/np.sqrt(2)
        def info(v):
            first = clock(v)
            rate = 1j*(clock(energy*v)-energy*first)
            direct = -1j*sum(raised(v, i)-lowered(v, i) for i in (0, 1))/np.sqrt(2)
            assert np.allclose(rate, direct, atol=1e-12, rtol=0)
            assert abs(np.vdot(v, first)) < 1e-12 and abs(np.vdot(v, rate)) < 1e-12
            return 4*np.sum(abs(first)**2), 4*np.sum(abs(rate)**2)
        probe = np.zeros_like(c)
        probe[1, 2] = 1
        info(probe)                           # both terms of the commutator contribute
        product = np.zeros_like(c)
        product[0, 0] = 1
        assert np.allclose(info(product), 4)
        errors.append(max(info(c))-limit)
        excited = np.sum((n1+n2)*c**2)/J
        print(f"{J} copies: both pulses {info(c)[0]:.4f} {info(c)[1]:.4f}, product 4, "
              f"excited fraction {excited:.4f}")
    assert np.allclose(np.divide(errors[:-1], errors[1:]), 4, atol=.4) and abs(errors[-1]) < .02


def main():
    check_generator()
    check_flat()
    check_copies()
    jobs = [(5, False), (3, False), (3, True), (5, True)]
    with ProcessPoolExecutor(4) as pool:
        fine, coarse, *wrong = pool.map(run, jobs)
    for out in (coarse, fine, *wrong):
        name = "violated at one time" if out["violate"] else "solved at three times"
        print(f"Cutoff {out['cutoff']}, constraints {name}: total information, lower bound "
              f"{out['bound']:.1e}, one squeezed state {out['state']:.1e}, isotropic vacuum {out['vacuum']:.1f}")
        assert out["symplectic"] < 1e-5
        assert out["bound"] <= out["state"]*(1+1e-6)
    for out in (coarse, fine):
        print("  largest value on the unit ball at t = 0, 0.1, 0.2:",
              *(f"{v:.1e}" for v in out["worst"]))
        print(f"  ADM {out['adm']:.2e}, clock rate {out['rates']:.2e}, "
              f"clock rate with ADM-only squeezing {out['separate']:.2e}")
        print("  largest value at held-out times 0.04 and 0.16:",
              *(f"{v:.1e}" for v in out["held_out"]))
        assert max(out["held_out"]) < 1e-3
        assert max(out["held_out"]) < 3*max(out["worst"])
        assert np.isclose(out["state"], out["adm"]+out["rates"])
        assert max(out["worst"]) < 1e-3
    assert fine["bound"] < 1e-2*coarse["bound"] and fine["state"] < 1e-4*fine["vacuum"]
    assert fine["rates"] < .1*fine["separate"]
    assert abs(wrong[0]["bound"]/wrong[1]["bound"]-1) < .05 and wrong[1]["bound"] > 1e-2


if __name__ == "__main__":
    main()
