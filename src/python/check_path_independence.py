"""Which local dynamics make two normal displacements commute up to a shift?

Appendix J.1. All fields depend on three periodic coordinates. The closing
relation is linear in the Lagrangian density, so its solutions within a trial
class are the null space of a matrix built from random fields. Curvature and
functional derivatives come from complex steps, without the expected answer.
"""

import numpy as np

step = 1e-20


def resize(size):
    """Set the number of grid points per direction."""
    global n, grid, wave
    n = size
    grid = np.stack(np.meshgrid(*[2*np.pi*np.arange(n)/n]*3, indexing="ij"))
    wave = np.stack(np.meshgrid(*[np.fft.fftfreq(n, 1/n)]*3, indexing="ij"))
    wave[2*np.abs(wave) == n] = 0


resize(20)


def d(f):
    """Spectral gradient. The new index comes first."""
    F = np.fft.fftn(f, axes=(-3, -2, -1))
    k = wave.reshape((3,)+(1,)*(f.ndim-3)+(n,)*3)
    out = np.fft.ifftn(1j*k*F, axes=(-3, -2, -1))
    if np.isrealobj(f):
        return out.real
    # Transform the real and imaginary parts apart to keep the small step.
    return d(f.real)+1j*d(f.imag)


def ein(s, *a):
    left, right = s.split("->")
    return np.einsum(",".join(t+"..." for t in left.split(","))+"->"+right+"...", *a)


def inverse(q):
    return np.moveaxis(np.linalg.inv(np.moveaxis(q, (0, 1), (-2, -1))), (-2, -1), (0, 1))


def volume(q):
    return np.sqrt(ein("i,i->", q[0], np.cross(q[1], q[2], axis=0)))


def geometry(q, f):
    """Volume, inverse metric, Ricci tensor, gradient and Laplacian of f."""
    u, r, dq = inverse(q), volume(q), d(q)
    low = (ein("ijl->lij", dq)+ein("jil->lij", dq)-dq)/2
    G = ein("kl,lij->kij", u, low)
    dG = d(G)
    ricci = (ein("kkij->ij", dG)-ein("jkik->ij", dG)
             + ein("kkl,lij->ij", G, G)-ein("kjl,lik->ij", G, G))
    df = d(f)
    lap = ein("ij,ij->", u, d(df)-ein("kij,k->ij", G, df))
    return r, u, ricci, df, lap


def densities(q, f, K, V):
    """Trial Lagrangian densities, polynomial in the velocities K and V."""
    r, u, ricci, df, lap = geometry(q, f)
    up = ein("ij,jk->ik", u, K)
    k1, k2 = ein("ii->", up), ein("ij,ji->", up, up)
    k3 = ein("ij,jk,ki->", up, up, up)
    R = ein("ij,ij->", u, ricci)
    g = ein("ij,j->i", u, df)
    g2 = ein("i,i->", g, df)
    Rup = ein("ij,jk->ik", u, ricci)
    Kg = ein("ij,j->i", K, g)
    rk = ein("ij,ji->", Rup, up)
    kg = ein("i,i->", Kg, g)
    pairs = [k2, k1*k1, k1*V, V*V]
    L = [c*t for t in [R, g2, lap, np.ones_like(R)]+pairs for c in (np.ones_like(f), f, f*f)]
    # Velocity terms of degree two with curvature or scalar gradients.
    L += [s*t for s in (R, g2, lap) for t in pairs]
    L += [ein("ij,jk,ki->", Rup, up, up), rk*k1, rk*V,
          ein("ij,i,j->", u, Kg, Kg), kg*k1, kg*V]
    # Ultralocal terms of degree four.
    L += [k2**2, k2*k1**2, k1**4, k1*k3, k2*V**2, k1**2*V**2, k1*V**3, k3*V, V**4,
          k1*k2*V, k1**3*V]
    L += [g2**2]    # beyond two spatial derivatives, used as a control
    return r*np.array(L)


def smooth(rng, shape=()):
    """Random real trigonometric polynomial with frequencies up to one."""
    m = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 1, -1], [1, 0, 1]])
    a = rng.normal(size=shape+(6, 2))/3
    p = np.einsum("ma,axyz->mxyz", m, grid)
    return np.einsum("...m,mxyz->...xyz", a[..., 0], np.cos(p))+np.einsum(
        "...m,mxyz->...xyz", a[..., 1], np.sin(p))


def sample(rng):
    q = np.eye(3)[..., None, None, None]*1.+.05*sym_part(smooth(rng, (3, 3)))
    return q, .4*smooth(rng)+.3, sym_part(smooth(rng, (3, 3)))/2, smooth(rng), smooth(rng), smooth(rng)


def sym_part(t):
    return t+np.swapaxes(t, 0, 1)


def shift(q, f, N, M):
    X = ein("ij,j->i", inverse(q), N*d(M)-M*d(N))
    dX = d(X)
    lie = ein("k,kij->ij", X, d(q))+ein("ik,kj->ij", dX, q)+ein("jk,ik->ij", dX, q)
    return lie, ein("k,k->", X, d(f))


def residual(rng):
    """{H[N],H[M]} minus the generator of the shift, for each density."""
    q, f, K, V, N, M = sample(rng)
    along = lambda a: densities(q+2j*step*a*K, f+1j*step*a*V, K, V).imag/step
    bracket = np.mean(M*along(N)-N*along(M), axis=(-3, -2, -1))
    lie, move = shift(q, f, N, M)
    # Momenta are the velocity derivatives, with dq/dt = 2K.
    gen = densities(q, f, K+.5j*step*lie, V+1j*step*move).imag/step
    return bracket-np.mean(gen, axis=(-3, -2, -1))


def solve(A):
    A = A/np.linalg.norm(A, axis=1)[:, None]
    _, s, W = np.linalg.svd(A)
    null = int(np.sum(s < 1e-7*s[0]))+A.shape[1]-len(s)
    return A, s, W[A.shape[1]-null:]


def expected(size):
    """b(f), c(f), U(f) up to degree two, with the fixed velocity terms."""
    rows = []
    unit = np.eye(3)
    first = np.array([[0, 1, 0], [0, 0, 2], [0, 0, 0]])     # derivative on 1, f, f^2
    for b in unit:                                             # b (R + K.K - K^2) - 2 b' lap - 2 b' K V - 2 b'' V^2
        z, b1 = np.zeros(size), first@b
        z[0:3], z[6:9], z[12:15], z[15:18] = b, -2*b1, b, -b
        z[18:21], z[21:24] = -2*b1, -2*(first@b1)
        rows.append(z)
    for c in unit:                                             # c (|df|^2 - V^2)
        z = np.zeros(size)
        z[3:6], z[21:24] = c, -c
        rows.append(z)
    for U in unit:
        z = np.zeros(size)
        z[9:12] = U
        rows.append(z)
    return np.array(rows)


def check_class():
    rng = np.random.default_rng(7)
    full = np.array([residual(rng) for _ in range(75)])
    A, s, null = solve(full[:, :-1])
    E = expected(A.shape[1])
    assert null.shape[0] == 9, s[-12:]
    assert np.abs(A@E.T).max() < 1e-7
    Q = np.linalg.qr(E.T)[0]
    gap = np.linalg.norm(null-(null@Q)@Q.T)
    assert gap < 1e-6
    print(f"{A.shape[1]} trial densities, {null.shape[0]} solutions, "
          f"singular values {s[-10]:.1e} | {s[-9]:.1e}, distance from (J.2) {gap:.1e}")
    # A quartic gradient energy admits the square of the scalar kinetic term.
    A, s, null = solve(full)
    z = np.zeros(A.shape[1])
    z[-1], z[-1-3], z[24+7] = 1, 1, -2
    assert null.shape[0] == 10 and np.abs(A@z).max() < 1e-7
    print("With a quartic gradient energy: 10 solutions, including the square of the scalar density")


def hamiltonian(q, p, f, v, b, c, U, trace, lap, quartic):
    """Energy density at momenta p (geometry) and v (scalar)."""
    r, u, ricci, df, Lf = geometry(q, f)
    P = ein("ik,kl,jl->ij", q, p/r, q)
    s = v/r
    B, B1, B2 = b(f)
    # L_2 = B (K.K - trace K^2) - 2 B1 K V + z V^2 / 2
    z = -4*B2-2*c
    t = ein("ij,ij->", u, P)
    # Trace of 2P = 2B K - 2B trace k q - 2 B1 V q, and s = -2 B1 k + z V.
    a11, a12, a21, a22 = B*(1-3*trace), -3*B1, -2*B1, z
    det = a11*a22-a12*a21
    k, V = (a22*t-a12*s)/det, (a11*s-a21*t)/det
    K = (P+(B*trace*k+B1*V)*q)/B
    k2 = ein("ij,kl,ik,jl->", u, u, K, K)
    grad = ein("ij,i,j->", u, df, df)
    H = B*(k2-trace*k*k)-2*B1*k*V+z*V*V/2-B*ein("ij,ij->", u, ricci)-c*grad+U(f)
    H = H+lap*2*B1*Lf+quartic*t**4
    return r*H, 2*K, V


def bracket(rng, **change):
    q, f, K, V, N, M = sample(rng)
    p, v = ein("ik,jk->ij", K, np.eye(3))+.3*np.eye(3)[..., None, None, None], V
    args = dict(b=lambda x: (1+.2*x+.1*x*x, .2+.2*x, .2), c=-1.1, U=lambda x: .7+x**3,
                trace=1, lap=1, quartic=0)
    args.update(change)
    H = lambda q, f, p=p, v=v: hamiltonian(q, p, f, v, **args)[0]
    # The velocities are the momentum derivatives, also for the modified energies.
    e = np.eye(3)
    dq = np.array([[H(q, f, p=p+.5j*step*(np.einsum("i,j->ij", e[i], e[j])
                                          + np.einsum("i,j->ij", e[j], e[i]))[..., None, None, None]).imag
                    for j in range(3)] for i in range(3)])/step
    df = H(q, f, v=v+1j*step).imag/step
    side = lambda a: H(q+1j*step*a*dq, f+1j*step*a*df).imag/step
    left = np.mean(N*side(M)-M*side(N))
    lie, move = shift(q, f, N, M)
    right = np.mean(ein("ij,ij->", p, lie)+v*move)
    return left-right, right


def check_energy():
    """Same relation for the energy, from momentum derivatives of its own."""
    rng = lambda: np.random.default_rng(11)
    error, size = bracket(rng())
    assert abs(error/size) < 1e-7
    print(f"Nonminimal energy: relative error {abs(error/size):.1e}")
    for name, change in (("trace coefficient 0.8", dict(trace=.8)),
                         ("scalar Laplacian omitted", dict(lap=0)),
                         ("quartic trace of the momentum", dict(quartic=.05))):
        error, size = bracket(rng(), **change)
        assert abs(error/size) > 1e-3
        print(f"  {name}: {abs(error/size):.1e}")


if __name__ == "__main__":
    check_class()
    check_energy()
