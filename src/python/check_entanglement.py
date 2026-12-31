"""Entanglement, relative entropy and the Einstein coefficient (lattice note, Section 1).

The matter vacuum is the ground state of nearest-neighbour oscillators on a
cubic lattice. No gravitational coupling enters its Hamiltonian. The area
density of its entropy is computed first, and only then compared with
null focusing in exact solutions.
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
from scipy.special import ellipk
import sympy as sp


# --- One transverse momentum: H = sum p^2 + m2 x^2 + (x_j-x_{j+1})^2 over 2 ---

def modulus(m2):
    b = 2+m2
    k = 2/(b+np.sqrt(b*b-4))
    return k, 1-k*k


def level(m2):
    """Lowest modular energy. The others are its odd multiples."""
    k, c = modulus(m2)
    return np.pi*ellipk(c)/ellipk(k*k)


def slope(m2):
    """Weight per site of the lattice boost. Tends to 2 pi at small m2."""
    k, c = modulus(m2)
    return 4*np.sqrt(k)*ellipk(c)


def entropy(m2):
    e = level(m2)
    e = e*np.arange(1, int(60/e)+3, 2)
    return np.sum(e/np.expm1(e)-np.log(-np.expm1(-e)))


def boost(m2, n):
    """Position and momentum blocks of K for sites 1..n right of the cut."""
    j = np.arange(1, n+1)
    a = slope(m2)
    M = np.diag(a*(m2*(j-.5)+2*j-1))
    M -= np.diag(a*j[:-1], 1)+np.diag(a*j[:-1], -1)
    return M, a*(j-.5)


def correlators(m2, n):
    q = 2*np.pi*np.arange(8192)/8192
    w = np.sqrt(m2+4*np.sin(q/2)**2)
    c = np.cos(np.outer(np.arange(n), q))
    d = np.abs(np.subtract.outer(np.arange(n), np.arange(n)))
    return (c@(1/w)/(2*q.size))[d], (c@w/(2*q.size))[d]


def check_boost():
    worst = 0
    for m2, n in ((1., 60), (.25, 80), (.04, 180)):
        M, N = boost(m2, n)
        r = np.sqrt(N)
        w, U = np.linalg.eigh(r[:, None]*M*r)
        t = np.sqrt(w)
        assert np.allclose(t[:4]/level(m2), [1, 3, 5, 7], rtol=1e-9)
        c = 1/np.tanh(t/2)/2
        X = r[:, None]*((U*(c/t))@U.T)*r
        P = ((U*(c*t))@U.T)/r[:, None]/r
        X0, P0 = correlators(m2, 12)
        worst = max(worst, abs(X[:12, :12]-X0).max(), abs(P[:12, :12]-P0).max())
        # A long block has two distant ends, hence twice the entropy.
        XB, PB = correlators(m2, 160)
        nu = np.sqrt(np.linalg.eigvals(XB@PB).real)
        nu = nu[nu > .5+1e-12]
        S = np.sum((nu+.5)*np.log(nu+.5)-(nu-.5)*np.log(nu-.5))
        assert abs(S/2-entropy(m2)) < 1e-7
    assert worst < 1e-13
    print(f"Lattice boost against vacuum correlators: {worst:.1e}")


def area_density():
    """Entropy per unit area of the cubic lattice, in inverse squared spacings."""
    values = []
    for L in (32, 64, 128):
        s = 4*np.sin(np.pi*(np.arange(L//2)+.5)/L)**2
        i, j = np.triu_indices(s.size)
        weight = np.where(i == j, 1, 2)
        values.append(sum(w*entropy(m) for w, m in zip(weight, s[i]+s[j]))/s.size**2)
    d1, d2 = np.diff(values)
    assert abs(d1/d2-4) < 1e-3  # midpoint sums of a logarithmic integrand
    eta = values[-1]+d2/3
    # The mass dependence is that of one massless scalar on a line.
    assert abs((entropy(1e-6)-entropy(1e-4))/np.log(100)-1/12) < 1e-4
    print(f"Area density {eta:.7f}/a^2, G = {1/(4*eta):.4f} a^2, g^2 = {2*np.pi/eta:.3f} a^2")
    return eta


def check_direction():
    """The leading entropy of the cubic lattice depends on the cut direction.

    Layers normal to (1,1,0) couple through 1+exp(ip). Removing its phase and
    rescaling the oscillators gives the chain above with a different mass.
    """
    axial, diagonal = [], []
    for L in (64, 128, 256):
        p = 2*np.pi*(np.arange(L//2)+.5)/L
        s = 4*np.sin(p/2)**2
        axial.append(np.mean([[entropy(a+b) for a in s] for b in s]))
        m2 = (4+s[:, None])/(2*np.cos(p/2))-2
        diagonal.append(np.mean([[entropy(m) for m in row] for row in m2])/np.sqrt(2))
    axial, diagonal = (v[2]+(v[2]-v[1])/3 for v in (axial, diagonal))
    assert abs(axial-.024262) < 1e-6 and abs(diagonal-.028058) < 1e-6

    # Without the chain map: half of a periodic square lattice at fixed k_z.
    L, kz = 32, 2.
    k = 4*np.sin(np.pi*np.arange(L)/L)**2
    w = np.sqrt(k[:, None]+k+4*np.sin(kz/2)**2)
    X, P = np.fft.ifft2(.5/w).real, np.fft.ifft2(w/2).real
    x, y = np.indices((L, L))
    inside = (x+y) % L < L//2
    x, y = x[inside], y[inside]
    dx, dy = np.subtract.outer(x, x) % L, np.subtract.outer(y, y) % L
    nu = np.sqrt(np.linalg.eigvals(X[dx, dy]@P[dx, dy]).real)
    nu = nu[nu > .5+1e-12]
    S = np.sum((nu+.5)*np.log(nu+.5)-(nu-.5)*np.log(nu-.5))/(2*L)
    p = 2*np.pi*(np.arange(L)+.5)/L
    chain = np.mean([entropy((4+4*np.sin(kz/2)**2)/(2*abs(np.cos(q/2)))-2) for q in p])
    assert abs(S/chain-1) < 1e-4
    print(f"Cut normal to (1,1,0): density {diagonal:.7f}/a^2, "
          f"{100*(diagonal/axial-1):.1f}% above the axial cut")


# --- Coherent states ---

def check_fock():
    """One mode: the displacement leaves S fixed and costs e |z|^2."""
    e, z, n = 1.1, .45-.3j, 70
    a = np.diag(np.sqrt(np.arange(1, n)), 1)
    p = np.exp(-e*np.arange(n))
    p /= p.sum()
    D = expm(z*a.conj().T-np.conj(z)*a)
    rho = D@np.diag(p)@D.conj().T
    K = np.diag(-np.log(p))
    # Compare entropies through the spectrum of the displaced state.
    q = np.linalg.eigvalsh(rho)
    q = q[q > 1e-15]
    S = -np.sum(q*np.log(q))
    S0 = -np.sum(p*np.log(p))
    cost = np.trace(rho@K).real-S
    assert abs(S-S0) < 1e-10 and abs(cost-e*abs(z)**2) < 1e-10
    print(f"Displaced mode: entropy change {S-S0:.1e}, relative entropy {cost:.6f}")


def null_curvature(m, h, s0=.35):
    """Second null derivative of D for a packet of physical mass m, spacing h."""
    m2 = (m*h)**2
    n = 2*round(12/h)
    x = (np.arange(n)-n//2+.5)*h
    q = 2*np.pi*np.fft.rfftfreq(n)
    w = np.sqrt(m2+4*np.sin(q/2)**2)/h
    f0 = np.exp(-(x-.6)**2/.8)*np.cos(1.7*x)
    g0 = np.exp(-(x-.2)**2)*np.sin(.9*x+.4)
    fk, gk = np.fft.rfft(f0), np.fft.rfft(g0)

    def data(t):
        f = np.fft.irfft(fk*np.cos(w*t)+gk*t*np.sinc(w*t/np.pi), n)
        g = np.fft.irfft(gk*np.cos(w*t)-fk*w*np.sin(w*t), n)
        return f, g

    def D(c, t):
        f, g = data(t)
        j = np.arange(1, n-c+1)
        onsite = (g[c:]**2+m*m*f[c:]**2)/2
        bond = np.diff(f[c:])**2/(2*h*h)
        return slope(m2)*h*h*(np.sum((j-.5)*onsite)+np.sum(j[:-1]*bond))

    c0 = n//2+round(s0/h)
    left, mid, right = (D(c0+k, s0+k*h) for k in (-1, 0, 1))
    f, g = data(s0)
    flux = np.mean(g[c0-1:c0+1])+(f[c0]-f[c0-1])/h
    return (left-2*mid+right)/h**2, 2*np.pi*flux**2


def check_null():
    for m in (0., .8, 2.):
        err = []
        for h in (.05, .025, .0125):
            value, target = null_curvature(m, h)
            err.append(abs(value/target-1))
        assert err[2] < 2e-3 and err[0] > 3*err[1] > 9*err[2], (m, err)
        print(f"Null curvature of relative entropy, m={m}: errors", *(f"{e:.1e}" for e in err))


def check_induced():
    """One covariant proper-time cutoff gives both coefficients."""
    s, e, k = sp.symbols("s epsilon k", positive=True)
    transverse = sp.integrate(sp.exp(-k**2*s)*k/(2*sp.pi), (k, 0, sp.oo))
    eta = sp.integrate(transverse/(12*s), (s, e, sp.oo))
    B = sp.integrate((4*sp.pi*s)**-2*(s/6)/(2*s), (s, e, sp.oo))
    energy = -sp.integrate((4*sp.pi*s)**-2/(2*s), (s, e, sp.oo))
    assert sp.simplify(eta-4*sp.pi*B) == 0
    assert sp.simplify(energy/(2*B)+sp.Rational(3, 2)/e) == 0
    print("Induced coefficients: eta =", eta, " B =", B, " Lambda =", sp.simplify(energy/(2*B)))


# --- Focusing in exact solutions ---

def geometry(metric, phi, x):
    """Connection, and the residual R_ab - phi_a phi_b (g = 1)."""
    inv = metric.inv()
    G = [[[sp.simplify(sum(inv[a, d]*(sp.diff(metric[d, b], x[c])+sp.diff(metric[d, c], x[b])
          - sp.diff(metric[b, c], x[d])) for d in range(4))/2)
           for c in range(4)] for b in range(4)] for a in range(4)]
    u = [sp.diff(phi, y) for y in x]

    def ricci(b, c):
        return sum(sp.diff(G[a][b][c], x[a])-sp.diff(G[a][b][a], x[c])
                   + sum(G[a][a][d]*G[d][b][c]-G[a][c][d]*G[d][b][a] for d in range(4))
                   for a in range(4))
    residual = sp.Matrix(4, 4, lambda b, c: sp.simplify(ricci(b, c)-u[b]*u[c]))
    root = sp.sqrt(-metric.det())
    box = sp.simplify(sum(sp.diff(root*inv[a, a]*u[a], x[a]) for a in range(4))/root)
    return G, u, residual, box


def solutions():
    x = t, r, y, z = sp.symbols("t r y z", positive=True)
    p = sp.Rational(1, 2), sp.Rational(2, 3), -sp.Rational(1, 6)
    kasner = sp.diag(-1, *(t**(2*q) for q in p))
    amplitude = sp.sqrt(1-sum(q*q for q in p))
    c = sp.Rational(3, 5)
    F = 1-1/r
    static = sp.diag(-F**c, F**-c, r**2*F**(1-c), r**2*F**(1-c)*sp.sin(y)**2)
    n = sp.Rational(2, 3)
    power = sp.diag(-1, *[t**(2*n)]*3)
    return x, {
        "anisotropic expansion": (kasner, amplitude*sp.log(t), (1.3, .2, .1, .4), True),
        "static scalar field": (static, sp.sqrt((1-c**2)/2)*sp.log(F), (.2, 1.6, 1.1, .3), True),
        "exponential potential": (power, sp.sqrt(2*n)*sp.log(t), (1.2, .1, .2, .3), False),
    }


def focusing(g, G, x0, k, screen):
    """A''/A at a cut with vanishing expansion and shear, from nearby geodesics."""
    def rhs(_, state):
        X, V = state[:4], state[4:]
        return np.concatenate([V, -np.einsum("abc,b,c", G(X), V, V)])

    def area(tau):
        delta = 1e-4
        ends = []
        for e in screen:
            dk = -np.einsum("abc,b,c", G(x0), k, e)
            pair = [solve_ivp(rhs, (0, tau), np.concatenate([x0+q*e, k+q*dk]),
                              method="DOP853", rtol=1e-13, atol=1e-14).y[:4, -1]
                    for q in (delta, -delta)]
            ends.append((pair[0]-pair[1])/(2*delta))
        centre = solve_ivp(rhs, (0, tau), np.concatenate([x0, k]), method="DOP853",
                           rtol=1e-13, atol=1e-14).y[:4, -1]
        J = np.array(ends)
        return np.sqrt(np.linalg.det(J@g(centre)@J.T))

    step = .08
    a, b = ((area(q)+area(-q)-2)/q**2 for q in (step, step/2))
    return (4*b-a)/3


def check_focusing(eta):
    x, cases = solutions()
    rng = np.random.default_rng(7)
    g2 = 2*np.pi/eta
    for name, (metric, phi, x0, free) in cases.items():
        G, u, residual, box = geometry(metric, phi, x)
        f = sp.simplify(residual[0, 0]/metric[0, 0])
        assert all(sp.simplify(q) == 0 for q in residual-f*metric)
        assert (f == 0 and box == 0) if free else (f != 0 and box != 0)
        # Contracted Bianchi identity: box(phi) d phi = d f.
        assert all(sp.simplify(box*u[a]-sp.diff(f, x[a])) == 0 for a in range(4))
        gn = sp.lambdify([x], metric, "numpy")
        Gn = sp.lambdify([x], G, "numpy")
        x0 = np.array(x0)
        frame = np.diag(1/np.sqrt(np.abs(np.diag(gn(x0)))))
        slope0 = np.array([float(q.subs(dict(zip(x, x0)))) for q in u])/np.sqrt(g2)
        connection = lambda X: np.array(Gn(X), dtype=float)
        worst = largest = 0
        for _ in range(3):
            O = np.linalg.qr(rng.normal(size=(3, 3)))[0]
            k = frame@np.r_[1, O[0]]
            screen = [frame@np.r_[0, o] for o in O[1:]]
            bend = eta*focusing(gn, connection, x0, k, screen)
            matter = 2*np.pi*(k@slope0)**2
            worst = max(worst, abs(bend+matter)/eta)
            largest = max(largest, abs(bend)/eta)
        # Entanglement entropy alone does not change, so it would demand bend = 0.
        assert worst < 1e-4 and largest > .02, (name, worst, largest)
        print(f"{name}: balance residual {worst:.1e}, focusing up to {largest:.3f}, box phi = {box}")


def check_null_cone():
    """Nine null directions leave only multiples of the metric."""
    s = sp.Rational(3, 5), sp.Rational(4, 5)
    null = [(1, *(q if i == j else 0 for j in range(3))) for i in range(3) for q in (1, -1)]
    null += [(1, *s, 0), (1, s[0], 0, s[1]), (1, 0, *s)]
    pairs = [(i, j) for i in range(4) for j in range(i, 4)]
    M = sp.Matrix([[k[i]*k[j]*(1 if i == j else 2) for i, j in pairs] for k in null])
    kernel, = M.nullspace()
    eta = sp.Matrix([0 if i != j else (-1 if i == 0 else 1) for i, j in pairs])
    assert (kernel*eta[0]-eta*kernel[0]).is_zero_matrix


def check_independence(eta):
    """Area registers and matter in one pure state, with unrelated profiles."""
    rng = np.random.default_rng(3)
    matter = rng.normal(size=(3, 3))
    matter /= np.linalg.norm(matter)
    q = np.linalg.svd(matter, compute_uv=False)**2
    base = -np.sum(q*np.log(q))
    for counts in ((2, 2, 2), (3, 1, 2), (1, 3, 0)):
        for n in counts:
            # n Bell pairs across this cut, in the same state as the matter.
            state = np.kron(np.eye(2**n)/2**(n/2), matter)
            p = np.linalg.svd(state, compute_uv=False)**2
            assert abs(-np.sum(p*np.log(p))-n*np.log(2)-base) < 1e-12
    # The scalar lattice itself has fixed planar cuts, hence no focusing.
    second, _ = null_curvature(.8, .0125)
    assert second > 1
    g2 = 2*np.pi/eta
    ratios = [(2*np.pi-eta*c*g2)/(2*np.pi) for c in (0, .5, 1, 2)]
    assert np.allclose(ratios, [1, .5, 0, -1])
    print(f"Fixed geometry: unbalanced relative entropy {second:.3f} per unit area")


if __name__ == "__main__":
    check_boost()
    check_fock()
    check_null()
    check_null_cone()
    check_induced()
    density = area_density()
    check_direction()
    check_focusing(density)
    check_independence(density)
