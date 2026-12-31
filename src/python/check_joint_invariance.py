"""Which local energies allow states without a readable local clock?

Appendix J.2. The bracket of two normal pulses has to vanish wherever both
constraints hold. No displacement is prescribed. The momentum constraint is
solved numerically for random periodic fields. The curvature can be adjusted
to solve the other constraint and does not enter the bracket.
"""

from concurrent.futures import ProcessPoolExecutor

import numpy as np

from check_path_independence import d, resize, ein, geometry, smooth, step, sym_part, volume

LABELS = ["PP", "P2", "Ps", "s2", "PP^2", "PP P2", "P4", "P P3", "s4", "PP s2", "P2 s2",
          "P s3", "P3 s", "PP P s", "P^3 s"]


def kinetic(q, P, s):
    """Even kinetic functions up to degree four, P with upper indices."""
    m = ein("ij,jk->ik", q, P)
    t, t2, t3 = ein("ii->", m), ein("ij,ji->", m, m), ein("ij,jk,ki->", m, m, m)
    return np.array([t2, t*t, t*s, s*s, t2**2, t2*t*t, t**4, t*t3, s**4, t2*s*s, t*t*s*s,
                     t*s**3, t3*s, t2*t*s, t**3*s])


def velocities(q, P, s):
    """K_ij = (df/dP^ij)/2 and V = df/ds for every kinetic function."""
    K = np.empty((3, 3, len(LABELS))+s.shape)
    e = np.eye(3)
    for i in range(3):
        for j in range(3):
            E = (np.outer(e[i], e[j])+np.outer(e[j], e[i]))[..., None, None, None]/2
            K[i, j] = kinetic(q, P+1j*step*E, s).imag/step/2
    return K, kinetic(q, P, s+1j*step).imag/step


def lie(q, X):
    dX = d(X)
    a = ein("ik,kj->ij", dX, q)
    return ein("k,kij->ij", X, d(q))+a+np.swapaxes(a, 0, 1)


def lie_transpose(q, S):
    """Adjoint of X -> L_X q in the grid inner product, S symmetric."""
    return ein("kij,ij->k", d(q), S)-2*ein("iik->k", d(ein("ij,jk->ik", S, q)))


def constrain(q, f, P, s):
    """Add r L_X q to the momentum so that it satisfies the constraint."""
    r, u = volume(q), geometry(q, f)[1]
    raised = lambda X: r*ein("ik,kl,jl->ij", u, lie(q, X), u)
    target = -lie_transpose(q, r*P)-r*s*d(f)
    # Conjugate gradients, preconditioned by the flat Laplacian.
    k = np.fft.fftfreq(len(r), 1/len(r))**2
    k2 = k[:, None, None]+k[:, None]+k+.05
    solve = lambda v: np.fft.ifftn(np.fft.fftn(v, axes=(1, 2, 3))/k2, axes=(1, 2, 3)).real
    X, res = np.zeros_like(target), target.copy()
    way = solve(res)
    size = np.sum(res*way)
    for _ in range(400):
        A = lie_transpose(q, raised(way))
        a = size/np.sum(way*A)
        X += a*way
        res -= a*A
        if np.sum(res**2) < 1e-24*np.sum(target**2):
            break
        z = solve(res)
        new = np.sum(res*z)
        way, size = z+new/size*way, new
    else:
        raise RuntimeError("momentum constraint not solved")
    return P+raised(X)/r


def rows(rng, solved, pairs=7):
    q = np.eye(3)[..., None, None, None]+.07*sym_part(smooth(rng, (3, 3)))
    f, s, P = smooth(rng), .7*smooth(rng), .5*sym_part(smooth(rng, (3, 3)))
    if solved:
        P = constrain(q, f, P, s)
    scale = np.sqrt(np.mean(P**2))
    P, f = P/scale, f/np.sqrt(scale)
    s = s/np.sqrt(scale)                       # keeps the constraint
    K, V = velocities(q, P, s)
    out = []
    for _ in range(pairs):
        N, M = smooth(rng), smooth(rng)

        def along(a):
            r, u, ricci, df, lap = geometry(q[:, :, None]+2j*step*a*K, f+1j*step*a*V)
            w = np.array([ein("ij,ij->", u, ricci), lap, ein("ij,i,j->", u, df, df)])
            return (r*w).imag/step

        value = np.mean(M*along(N)-N*along(M), axis=(-3, -2, -1)).T.ravel()
        out.append(value/np.linalg.norm(value))
    return out


def expected():
    """Linear solutions, written as products of a kinetic and a potential term.

    The first is the Einstein ratio with equal speeds. The rest do not
    survive for a single energy f - b R - e lap - c |df|^2.
    """
    k = {name: i for i, name in enumerate(LABELS)}
    out = []

    def add(*terms):
        z = np.zeros((len(LABELS), 3))
        for name, w, c in terms:
            z[k[name], w] += c
        out.append(z.ravel())

    # f = PP - P2/2 with b = 1 and f = s2 with c = -1/4.
    add(("PP", 0, 1), ("P2", 0, -.5), ("s2", 2, -.25))
    for name in ("s2", "s4"):
        add((name, 0, 1))
    for name in ("PP", "P2", "PP^2", "PP P2", "P4", "P P3"):
        add((name, 2, 1))
    # A function F(P,s) in the Laplacian slot, with its two companions.
    power = {(2, 0): "P2", (1, 1): "Ps", (0, 2): "s2", (4, 0): "P4", (3, 1): "P^3 s",
             (2, 2): "P2 s2", (1, 3): "P s3", (0, 4): "s4"}
    for (a, b), name in power.items():
        terms = [(name, 1, 1)]
        if b:
            terms.append((power[a+1, b-1], 0, b/(2*(a+1))))
        if a:
            terms.append((power[a-1, b+1], 2, -a/(4*(b+1))))
        add(*terms)
    return np.array(out)


def sample(job):
    """Odd grids have no unpaired Fourier mode."""
    seed, solved = job
    resize(15)
    rng = np.random.default_rng(seed)
    return [row for _ in range(4) for row in rows(rng, solved)]


def spectrum(parts):
    A = np.concatenate(parts)
    _, s, W = np.linalg.svd(A)
    return A, s, W


def check_spins():
    """Copies of one qubit at the pole. The pulse J S_x moves the mean spin.

    A product preparation always reveals the pulse. Entangling the copies
    removes the information while the mean spin still concentrates.
    """
    previous = 1
    for J in (64, 256, 1024):
        m = np.arange(J+1)-J/2
        up = np.sqrt(J/2*(J/2+1)-m[:-1]*(m[:-1]+1))
        x = np.diag(up/2, 1)+np.diag(up/2, -1)
        product = np.zeros(J+1)
        product[-1] = 1
        w, U = np.linalg.eigh(x@x/np.sqrt(J)-np.diag(m))
        info = lambda v: 4*(np.sum((x@v)**2)-np.sum(v*(x@v))**2)/J
        pole = 2*np.sum(m*U[:, 0]**2)/J
        assert abs(info(product)-1) < 1e-12
        assert info(U[:, 0]) < .75*previous and 1-pole < 2/np.sqrt(J)
        previous = info(U[:, 0])
        print(f"{J} copies: information per copy 1 (product), {previous:.3f} (entangled), "
              f"mean spin {pole:.3f}")


def main():
    check_spins()
    E = expected()
    with ProcessPoolExecutor(4) as pool:
        parts = list(pool.map(sample, [(1, True), (2, True), (1, False), (2, False)]))
    A, s, W = spectrum(parts[:2])
    count = int(np.sum(s < 1e-7*s[0]))
    print(f"Constraint solved: {count} null directions, {s[-count-1]:.1e} | {s[-count]:.1e}")
    assert count == len(E) == 17
    Q = np.linalg.qr(E.T)[0]
    gap = np.linalg.norm(W[-17:]-(W[-17:]@Q)@Q.T)
    assert gap < 1e-6
    print(f"Distance from the predicted space {gap:.1e}")
    A, s, W = spectrum(parts[2:])
    count = int(np.sum(s < 1e-7*s[0]))
    print(f"Constraint violated: {count} null directions, {s[-count-1]:.1e} | {s[-count]:.1e}")
    assert count == 16 and np.abs(A@E[1:].T).max() < 1e-7 < np.abs(A@E[0]).max()


if __name__ == "__main__":
    main()
