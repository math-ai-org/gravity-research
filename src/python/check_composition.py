"""Appendix H. Tests of the operational assumptions and of their independence."""

from itertools import combinations, product

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm

from check_transport import (
    COMPLEMENT, ETA, PAULI, SINGLET, density_matrix, linear_terms, overlap_response,
    slots, transport_system,
)
from spin_extension import BASIS, inverse_metric, lagrangian


def filter_test():
    """Tomography after the same successful filter on both ports."""
    rho = np.outer(SINGLET, SINGLET)
    mixed = np.eye(4)/4
    diag = np.diag([np.sqrt(3), 1/np.sqrt(3)])
    R = expm(0.41j*PAULI[2])
    for F in (R, diag, R @ diag, diag @ R):
        gate = F/np.linalg.norm(F, ord=2)
        # A reversible dilation includes all unsuccessful outcomes.
        complement = np.eye(2)-gate.conj().T @ gate
        eig, V = np.linalg.eigh(complement)
        assert min(eig) > -1e-14
        failure = (V*np.sqrt(eig.clip(0))) @ V.conj().T
        np.testing.assert_allclose(gate.conj().T @ gate+failure.conj().T @ failure,
                                   np.eye(2), atol=1e-14)
        double = np.kron(gate, gate)
        success = double @ rho @ double.conj().T
        np.testing.assert_allclose(success, abs(np.linalg.det(gate))**2*rho, atol=1e-14)
        transform = np.array([[(np.trace(p @ F.conj().T @ q @ F)/2).real
                               for q in PAULI] for p in PAULI])
        np.testing.assert_allclose(transform.T @ ETA @ transform, ETA, atol=1e-14)
        if F is diag:
            np.testing.assert_allclose(transform[np.ix_([0, 3], [0, 3])],
                                       [[5/3, 4/3], [4/3, 5/3]])
            post = double @ mixed @ double.conj().T
            assert np.linalg.norm(post/np.trace(post)-mixed) > 0.1
    # Equal total occupation of every label in a two-port word.
    for n in range(2, 11):
        words = [w for w in product(range(n), repeat=2)
                 if len(set(w.count(i) for i in range(n))) == 1]
        assert words == ([(0, 1), (1, 0)] if n == 2 else [])
    print("Common filter: singlet fixed, mixed reference changed, boost verified.")


def one_record():
    """Compare raw signed readouts of two ensembles with the same density."""
    rng = np.random.default_rng(893)
    x = rng.normal(size=(7, 1+96+4))
    orthogonal = np.linalg.qr(rng.normal(size=(7, 7)))[0]
    y = orthogonal @ x
    np.testing.assert_allclose(x.T @ x, y.T @ y, atol=2e-14)
    w = rng.normal(size=96)

    def reading(a):
        return a[0]*(w @ a[1:97])-a[-4:] @ ETA @ a[-4:]/2

    np.testing.assert_allclose(sum(map(reading, x)), sum(map(reading, y)), atol=1e-13)
    # The same slope intensity split in two. Squaring separately needs two copies.
    def pair(t):
        signal = np.kron(t*PAULI[0], t*PAULI[0])
        return (SINGLET @ signal @ SINGLET).real
    for power, ratio in [(1, 1.), (2, 0.5)]:
        measured = 2*pair(1/np.sqrt(2))**power/pair(1.)**power
        np.testing.assert_allclose(measured, ratio)
    print("Equal intensity ensembles agree for one record. Squared reading halves.")


def gate(R, d, c, s):
    K = np.block([[np.array([[2*c]]), d[None, :]], [d[:, None], R]])
    return expm(-1j*s*K)


def direct_train(U, n, reset=False):
    """Uniform external one-particle state across n distinct bins."""
    # The n incoming bins have equal unit amplitude before normalization.
    internal = np.zeros(len(U)-1, complex)
    out = []
    for _ in range(n):
        state = U @ np.r_[1., internal]
        out.append(state[0])
        if not reset:
            internal = state[1:]
    return sum(out)/n


def averaged_train(U, N):
    """Closed sum of the binomially mixed finite train overlaps."""
    A, B, C, D = U[0, 0], U[0, 1:], U[1:, 0], U[1:, 1:]
    I = np.eye(len(D))
    WN = np.linalg.matrix_power((I+D)/2, N)
    v = np.linalg.solve(I-D, C)
    return A+B @ (v-2/N*np.linalg.solve(I-D, v-WN @ v))


def train_test():
    from math import comb
    R = np.array([[2., 1., 0.], [1., -1., 1.], [0., 1., 3.]])
    d = np.array([1., 1., 0.])
    c = 0.2
    U = gate(R, d, c, 0.37)
    np.testing.assert_allclose(U.conj().T @ U, np.eye(4), atol=1e-14)
    for N in (1, 2, 8, 37):
        direct = sum(comb(N-1, n-1)*direct_train(U, n) for n in range(1, N+1))/2**(N-1)
        np.testing.assert_allclose(direct, averaged_train(U, N), atol=2e-14)
    np.testing.assert_allclose(direct_train(U, 37, reset=True), U[0, 0])
    # The stationary solution is a comparison only.
    expected = c-d @ np.linalg.solve(R, d)/2
    errors, reset_errors = [], []
    for k in (4, 8, 16, 32, 64):
        U = gate(R, d, c, 1/k)
        errors.append(abs(-k*averaged_train(U, k**3).imag/2-expected))
        reset_errors.append(abs(-k*direct_train(U, 7, reset=True).imag/2-c))
    assert abs(expected-c) > 0.05
    assert errors[-1] < errors[0]/100 and reset_errors[-1] < reset_errors[0]/100
    print("Feedback and fresh inputs:", expected, c, "errors:", errors[-1], reset_errors[-1])


def phase_calibration():
    """Reconstruct the Hermitian block with real and relative-phase inputs."""
    rng = np.random.default_rng(155)
    m = rng.normal(size=(61, 61))+1j*rng.normal(size=(61, 61))
    K = (m+m.conj().T)/2
    basis = np.eye(len(K))

    def measure(matrix, x):
        return np.vdot(x, matrix @ x).real

    def difference(matrix, x, y):
        return measure(matrix, x+y)-measure(matrix, x-y)

    recovered = np.diag([measure(K, x) for x in basis]).astype(complex)
    for j, k in combinations(range(len(K)), 2):
        x, y = basis[j], basis[k]
        real = difference(K, x, y)/4
        imag = -difference(K, x, 1j*y)/4
        recovered[j, k] = real+1j*imag
        recovered[k, j] = real-1j*imag
    np.testing.assert_allclose(recovered, K, atol=2e-15, rtol=0)

    # Both gates fit every real calibration. Measure their phases before
    # comparing with the Schur formula for the two-mode generator.
    readings = []
    x, y = np.eye(2)
    for alpha in (0., 1.):
        K = np.array([[0, 1+1j*alpha], [1-1j*alpha, 1]])
        for z in (-2., -0.3, 0., 0.5, 1.):
            np.testing.assert_allclose(measure(K, [1., z]), 2*z+z*z, atol=1e-15)
        np.testing.assert_allclose(difference(K, x, 1j*y), -4*alpha)
        values = [-k*averaged_train(expm(-1j*K/k), k**3).imag/2 for k in (8, 16, 32, 64)]
        errors = np.abs(np.array(values)+(1+alpha**2)/2)
        assert errors[-1] < 3e-4 and np.all(errors[1:] < 0.3*errors[:-1])
        readings.append(float(values[-1]))
    print("Two-mode readings at s=1/64 with identical real calibration:", readings)


def full_transport():
    rng = np.random.default_rng(843)
    errors = []
    for _ in range(8):
        frame = np.eye(4)+0.05*rng.normal(size=(4, 4))
        metric = frame @ ETA @ frame.T
        dg = rng.normal(scale=0.1, size=(4, 4, 4))
        _, b = linear_terms(slots(metric, dg+dg.swapaxes(1, 2)))
        H = transport_system(density_matrix(metric))[:64, :64]
        R, d = COMPLEMENT.T @ H @ COMPLEMENT, COMPLEMENT.T @ b
        shift = rng.normal(scale=0.05, size=60)
        moved = d-R @ shift
        offset = (R @ shift/2-d) @ shift
        target = overlap_response(H)(b)
        row = []
        for k in (8, 16, 32, 64):
            values = []
            for source, c in ((d, 0.), (moved, offset)):
                U = gate(R, source, c, 1/k)
                amplitude = averaged_train(U, k**3)
                assert abs(amplitude) > 0.90
                values.append(-k*amplitude.imag/2)
            row.append(max(abs(np.array(values)-target)))
        errors.append(row)
    worst = np.max(errors, axis=0)
    print("60 internal modes, maximum errors before and after a shift:", worst)
    assert np.all(worst[1:] < 0.35*worst[:-1])


def extra_port():
    """The additional closed port changes the scalar cone at finite slope."""
    import sympy as sp
    v, w, lam = sp.symbols("v w lam", real=True)
    X = -v**2+w**2
    L = -X/2+lam*X**2
    momentum = sp.diff(L, v)
    gradient = sp.diff(L, w)
    # Chain rule at fixed canonical momentum. The shift bracket is unchanged.
    assert sp.expand(v*(-gradient)-momentum*w) == 0
    energy = momentum*v-L
    test = {v: 1, w: 0, lam: sp.Rational(1, 8)}
    assert energy.subs(test) == sp.Rational(7, 8)
    speed2 = -sp.diff(L, w, 2)/sp.diff(L, v, 2)
    assert speed2.subs(test) == sp.Rational(3, 5)
    for slope in (0., 0.5, 1.):
        U = gate(np.array([[-4.]]), np.array([-slope**2]), 0., 1/128)
        actual = -64*averaged_train(U, 128**3).imag
        assert abs(actual-slope**4/8) < 2e-5
    print("Additional port: unchanged displacement bracket, energy 7/8, speed² 3/5.")


def rate_tests():
    """Exact rank of the nine tests and independence of the two criteria."""
    import sympy as sp
    axes = [sp.eye(3)[:, i] for i in range(3)]
    points = [sign*e for e in axes for sign in (-1, 1)]
    points += [(3*axes[i]+4*axes[j])/5 for i in range(3) for j in range(i+1, 3)]
    controls = [sp.Matrix([1, *v]) for v in points]
    slots = [(i, j) for i in range(4) for j in range(i, 4)]
    tests = sp.Matrix([[(2 if i != j else 1)*k[i]*k[j] for i, j in slots]
                       for k in controls])
    eta = sp.diag(-1, 1, 1, 1)
    assert tests.rank() == 9 and (tests*sp.Matrix([eta[i, j] for i, j in slots])).is_zero_matrix
    for k in controls:
        a, x, y, z = k
        Q = sp.Matrix([[a+z, x-sp.I*y], [x+sp.I*y, a-z]])
        assert Q.rank() == 1 and Q.trace() == 2
    u = sp.Matrix(sp.symbols("u:4"))
    X = (u.T*eta*u)[0]
    z, dz = sp.symbols("z dz")
    base = z-X/2
    for F, join, null in ((base, True, True), (base+z**3, False, True),
                          (base+(X*(1+X))**2/8, True, False)):
        extra = F.subs(z, dz).subs(dict.fromkeys(u, 0))
        assert (sp.expand(F.subs(z, z+dz)-F-extra) == 0) == join
        H = sp.hessian(F, list(u)).subs(dict(zip(u, [1, 0, 0, 0])))
        assert all(((k.T*H*k)[0] == 0) == null for k in controls)
    print("Nine rank-one controls: rank 9, both independent failures verified.")


def diagonal_ricci(metric, coordinates):
    """Ricci tensor of a diagonal metric, before imposing the field equations."""
    import sympy as sp
    inv = metric.inv()

    def diff(u, i):
        return u.diff(coordinates[i])

    def connection(i, j, k):
        return inv[i, i]*(diff(metric[k, i], j)+diff(metric[j, i], k)-diff(metric[j, k], i))/2

    A = [sp.Matrix(4, 4, lambda i, k: connection(i, j, k)) for j in range(4)]

    def ricci(b, j):
        return sum(diff(A[j][i, b], i)-diff(A[i][i, b], j)
                   +(A[i]*A[j]-A[j]*A[i])[i, b] for i in range(4))
    return sp.simplify(sp.Matrix(4, 4, ricci))


def vacuum_branches():
    """Flat, expanding and negative-curvature patches of the affine theory."""
    import sympy as sp
    x = sp.Symbol("x", real=True)
    B, root, z = sp.symbols("B root z", positive=True)
    t, u, v = sp.symbols("t u v", real=True)
    flat = sp.diag(-1, 1, 1, 1)
    a = sp.exp(t*sp.sqrt(root/12))
    metrics = {0: flat, 1: sp.diag(-1, a*a, a*a, a*a), -1: 12*flat/(root*z*z)}
    tensors = {}
    for sign, metric in metrics.items():
        ric = diagonal_ricci(metric, (t, u, v, z))
        assert sp.simplify(ric-sign*root*metric/4) == sp.zeros(4)
        assert sp.simplify(sp.trace(metric.inv()*ric)-sign*root) == 0
        tensors[sign] = ric
    for power in (3, 4, 9):
        alpha = B/((power-2)*root**(power-1))
        f = B*x+alpha*x**power
        slope = sp.diff(f, x)
        assert slope.subs(x, 0) == B and sp.diff(slope, x).subs(x, 0) == 0
        for sign, metric in metrics.items():
            value = sign*root
            trace = sp.simplify((x*slope-2*f).subs(x, value))
            eq = sp.simplify(slope.subs(x, value)*tensors[sign]-f.subs(x, value)*metric/2)
            allowed = sign != -1 or power % 2 == 1
            assert (trace == 0) == allowed and (eq == sp.zeros(4)) == allowed
            if allowed:
                assert sp.simplify(slope.subs(x, value)).is_positive
    print("Vacuum roots: zero and positive for p=3,4,9. Negative only for p=3,9.")


def same_data():
    """Two homogeneous solutions. Check the eleven harmonic Euler equations."""
    import sympy as sp
    X, y = sp.symbols("X y", real=True)
    scale, scalar = [], []
    common = []
    residuals = []
    for power in (0, 1, 2, 4):
        extra = (X**power*(1+X))**2/8 if power else sp.Integer(0)
        pressure = -X/2+extra
        L = pressure.subs(X, -y**2)
        p = sp.diff(L, y)
        assert p.subs(y, 1) == 1 and L.subs(y, 1) == sp.Rational(1, 2)
        assert sp.diff(p, y).subs(y, 1) == (2 if power else 1)
        if power:
            assert sp.Poly(extra, X).terms()[-1][0] == (2*power,)
            for slope in (-0.94, -1., -1.06):
                source = slope**power*(1+slope)
                U = gate(np.array([[-4.]]), np.array([source]), 0., 1/128)
                measured = -64*averaged_train(U, 128**3).imag
                assert abs(measured-float(extra.subs(X, slope))) < 1e-6
        kinetic = sp.lambdify(y, (p, sp.diff(p, y), y*p-L), "numpy")

        def rates(t, state):
            a, phi, v = state
            momentum, slope, energy = kinetic(v)
            expansion = np.sqrt(energy/3)
            return np.array([a*expansion, v, -3*expansion*momentum/slope])

        # Proper time, g = 1. Use a small interval inside both Legendre charts.
        sol = solve_ivp(rates, (0, 0.04), [1., 0., 1.], dense_output=True,
                        method="DOP853", rtol=1e-12, atol=1e-14, max_step=0.002)
        assert sol.success
        a, phi, v = sol.y
        np.testing.assert_allclose(a**3*kinetic(v)[0], 1., atol=3e-12, rtol=0)
        scale.append(a[-1])
        scalar.append(v[-1])

        def action(w, dw):
            base = lagrangian(w, dw, 1.)
            if not power:
                return base
            _, inv, vol = inverse_metric(w)
            x = dw[:, -1] @ inv @ dw[:, -1]
            return base+vol*(x**power*(1+x))**2/8

        def jet(t):
            a, phi, v = sol.sol(t)
            H = np.sqrt(kinetic(v)[2]/3)
            # Harmonic time has lapse a^3. Use the same ten metric components as §3.
            def pack(time, space):
                return np.einsum("aij,ij->a", BASIS, np.diag([time, space, space, space]))
            w = np.r_[pack(1-a**6, a*a-1), phi]
            dw = np.zeros((4, 11))
            dw[0] = np.r_[pack(-6*a**9*H, 2*a**5*H), a**3*v]
            eps = 1e-18
            momenta = np.array([action(w, dw+1j*eps*np.eye(4)[:, :1]*d).imag/eps
                                for d in np.eye(11)])
            force = np.array([action(w+1j*eps*d, dw).imag/eps for d in np.eye(11)])
            return momenta, force

        common.append(jet(0.)[0])
        for t in (0.01, 0.03):
            dt = 1e-5
            drift = sol.sol(t)[0]**3*(jet(t+dt)[0]-jet(t-dt)[0])/(2*dt)
            residuals.append(max(abs(drift-jet(t)[1])))
    np.testing.assert_allclose(common, np.tile(common[0], (4, 1)), atol=1e-14)
    assert max(residuals) < 2e-8
    assert min(scalar[1:]) > scalar[0]+0.005
    assert min(abs(np.array(scale[1:])-scale[0])) > 1e-7
    print("Matched initial data at proper time 0.04, scale and scalar velocity:", scale, scalar)
    print("Maximum harmonic Euler residual:", max(residuals))


if __name__ == "__main__":
    filter_test()
    one_record()
    train_test()
    phase_calibration()
    full_transport()
    extra_port()
    same_data()
    vacuum_branches()
    rate_tests()
