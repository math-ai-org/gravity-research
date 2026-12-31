"""Appendix I. Weak gates, reversible histories and an initially quiet scalar mode."""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm

from check_transport import ETA, PAULI, SINGLET

I, X, Y, Z = PAULI
UP = np.array([1., 0.])
LEFT = np.array([1., 1j])/np.sqrt(2)


def commutator(a, b):
    return a @ b @ a.conj().T @ b.conj().T


def physical_loops():
    """No input containing the curvature or a divided spatial increment."""
    def reading(loop, increment):
        # Smooth unitary combining the returned marker and the scalar phase.
        signal = expm(1j*increment*X) @ loop @ expm(1j*increment*Y)
        return np.angle(UP @ signal @ UP)

    errors = []
    for n in (8, 16, 32, 64, 128):
        s = 1/n
        steps = [expm(-1j*s*t*p) for t, p in ((0.5, X), (0.4, Y), (0.3, X), (0.2, Y))]
        first = commutator(*steps[:2])
        second = commutator(*steps[2:])
        u = np.sin(s)+0.4*(1-np.cos(s))
        joined = sum(reading(first @ second, sign*u) for sign in (1, -1))/(2*s*s)
        separate = sum(reading(first, sign*u) for sign in (1, -1))/(2*s*s)
        separate += reading(second, 0.)/s**2
        errors.append([abs(joined+1.52), abs(separate-joined)])
    errors = np.array(errors)
    print("Physical loops, rate and joining errors:", errors[[0, -1]])
    assert np.all(errors[1:] < 0.6*errors[:-1])


def tensor(*factors):
    result = factors[0]
    for factor in factors[1:]:
        result = np.kron(result, factor)
    return result


def observable(u):
    return np.einsum("i,ijk->jk", u, PAULI)


def weak_rate(s, z, u):
    """A single pointer. The order loop and the scalar gates need not commute."""
    initial = tensor(UP, SINGLET)
    loop = expm(1j*s**2*z*tensor(X+Z, I, I))
    Q = observable(u)
    phases = []
    for sign in (1, -1):
        a = expm(-0.5j*sign*s*tensor(X, Q, I))
        b = expm(-0.5j*sign*s*tensor(Y, I, Q))
        phases.append(np.angle(initial @ loop @ commutator(b, a) @ initial))
    return sum(phases)/(2*s**2)


def nine():
    axes = np.eye(3)
    vectors = [sign*e for e in axes for sign in (-1, 1)]
    vectors.extend((3*axes[i]+4*axes[j])/5 for i, j in ((0, 1), (0, 2), (1, 2)))
    return [np.r_[1., v] for v in vectors]


def inactive_ports():
    """Solve the six calibration conditions for each pointer matrix entry."""
    import sympy as sp
    pauli = [sp.eye(2), sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    coeff = sp.symbols("a:16")
    M = [sp.Matrix(2, 2, coeff[i:i+4]) for i in range(0, 16, 4)]
    equations = []
    for i in range(1, 4):
        for sign in (-1, 1):
            proj = (pauli[0]+sign*pauli[i])/2
            gate = (M[0]+sign*M[i])/2
            equations.extend(gate-proj*gate*proj)
    matrix, _ = sp.linear_eq_to_matrix(equations, coeff)
    assert matrix.rank() == 15
    assert matrix*sp.Matrix([v for m in pauli for v in m]) == sp.zeros(matrix.rows, 1)
    # Isotropy and additivity without silence on the inactive component
    # also allow a coupling to the trace, which changes the null tests.
    bad = []
    for k in nine():
        q = observable(k)
        np.testing.assert_allclose(tensor(q, q) @ SINGLET, 0., atol=1e-15)
        biased = q+np.trace(q)*I/4
        bad.append((SINGLET @ tensor(biased, biased) @ SINGLET).real)
    np.testing.assert_allclose(bad, 1.25)
    print("Six inactive-port tests: rank 15 of 16. Trace contamination:", bad[0])


def direct_tests():
    u = np.array([0.7, 0.2, -0.3, 0.42])
    z, y = 0.5, 0.3
    errors = []
    for n in (4, 8, 16, 32):
        s = 1/n
        value = weak_rate(s, z, u)
        joined = weak_rate(s, z+y, u)-value-weak_rate(s, y, 0*u)
        null = [weak_rate(s, z, u+k)+weak_rate(s, z, u-k)-2*value for k in nine()]
        errors.append([abs(value-(z-u @ ETA @ u/2)), abs(joined), max(abs(np.array(null)))])
    errors = np.array(errors)
    print("Weak gates, rate / join / finite null differences:", errors)
    assert np.all(errors[1:] < 0.31*errors[:-1])


def scalar_echo(s, m, u, reuse=True):
    """Use the same pair twice or two independent pairs."""
    state = tensor(LEFT, SINGLET) if reuse else tensor(LEFT, SINGLET, SINGLET)
    Q = observable(u)
    result = []
    for sign in (-1, 1):
        gates = []
        for i, pointer in enumerate((X, Y, Y, Z)):
            probes = [I]*(2 if reuse else 4)
            probes[i % len(probes)] = Q
            gate = expm(-1j*sign*s*tensor(pointer, *probes))
            gates.append(np.linalg.matrix_power(gate, m))
        outer = commutator(commutator(*gates[:2]), commutator(*gates[2:]))
        result.append(np.angle(state.conj() @ outer @ state))
    return sum(result)/(2*s**2)


def loop_echo(s, m, z):
    a, b = (np.linalg.matrix_power(expm(-1j*s**2*z*p), m) for p in (X, Y))
    return np.angle(UP @ commutator(a, b) @ UP)/s**2


def cubic_echo(n, z):
    """A single pointer, linear area gates only. The inverse outer word fixes the sign."""
    s = 1/n**3
    a, b = (np.linalg.matrix_power(expm(-1j*s**2*z*p), n**4) for p in (X, Y))
    outer = commutator(a, commutator(a, b))
    return np.angle(LEFT.conj() @ outer @ LEFT)/s**2


def sharpness():
    u, k = np.array([1., 0., 0., 0.]), nine()[0]
    defects = []
    for n in (4, 8, 16, 32, 64):
        s = 1/n**2
        # Test a fixed finite difference as well as the limiting polynomial.
        scalar = [scalar_echo(s, n, u+t*k) for t in (-1, 0, 1)]
        quadratic = [loop_echo(s, n*n, z) for z in (1., 2.)]
        defects.append([scalar[1], scalar[0]+scalar[2]-2*scalar[1],
                        quadratic[0], quadratic[1]-2*quadratic[0]])
    target = np.array([-8., -64., -2., -4.])
    errors = abs(np.array(defects)-target)
    print("Repeated gates, scalar / null difference / loop / join:", np.array(defects))
    assert np.all(errors[1:] < 0.4*errors[:-1])
    assert np.max(errors[-1]/abs(target)) < 0.005
    assert abs(scalar_echo(s, n, u+k, reuse=False)+72) < 0.3
    # A fixed number of elementary queries gives no residual nonlinear term.
    assert abs(scalar_echo(s, 1, u)) < 1e-5
    assert abs(loop_echo(s, 1, 1.)) < 1e-5
    cubic = np.array([[cubic_echo(k, z) for z in (-1., 0.5, 1.)] for k in (2, 4, 8, 16)])
    err = abs(cubic-np.array([-4., 0.5, 4.]))
    assert np.all(err[1:] < 0.1*err[:-1]) and np.max(err[-1]) < 0.0003
    print("Cubic echo for three linear inputs:", cubic[-1])


def orbit(theta0):
    ray = np.array([np.cos(theta0/2), np.sin(theta0/2)])
    generator = Z/np.sin(theta0)
    centre = generator-(ray @ generator @ ray)*I
    np.testing.assert_allclose(np.linalg.norm(centre @ ray), 1.)
    normal = np.linalg.norm((I-centre @ centre) @ ray)
    fourth = np.linalg.norm((centre @ centre) @ ray)**2
    np.testing.assert_allclose(fourth-1, normal**2, atol=1e-14)
    overlap = abs(ray @ expm(-0.5j*np.pi*centre) @ ray)
    np.testing.assert_allclose(normal, 2*abs(1/np.tan(theta0)), atol=1e-14)
    return normal, overlap


def histories():
    # The third coordinate is a spectator until a further operation couples it.
    x = np.eye(3)[:, 0]
    swap = np.eye(3)[[1, 0, 2]]
    phase = np.diag([1, 1j, -1])
    for delta, expected in [(0., 2), (np.pi/6, 3)]:
        mix = np.cos(delta)*np.eye(2)-1j*np.sin(delta)*X
        a = np.eye(3, dtype=complex)
        a[1:, 1:] = mix
        gates = [swap, phase, a]
        words = np.stack([x, expm(-0.3j*swap) @ x], axis=1)
        more = [gate @ words for gate in gates]
        A = np.concatenate([words, *more], axis=1)
        gram = A.conj().T @ A
        assert np.linalg.matrix_rank(gram, tol=1e-12) == expected
        for i, block in enumerate(more):
            r = slice(2+2*i, 4+2*i)
            schur = gram[r, r]-gram[r, :2] @ np.linalg.solve(gram[:2, :2], gram[:2, r])
            projector = words @ np.linalg.solve(gram[:2, :2], words.conj().T)
            outside = (np.eye(3)-projector) @ block
            np.testing.assert_allclose(schur, outside.conj().T @ outside, atol=1e-14)
    n = 1000
    step = expm(-0.5j*np.pi*X/n)
    assert abs(step[1, 0]) < 0.002 and abs(np.linalg.matrix_power(step, n)[1, 0]) > 0.999
    normal, overlap = orbit(np.pi/2)
    assert max(normal, overlap) < 1e-14
    normal, overlap = orbit(np.pi/4)
    assert overlap > 0.7
    print("Gram ranks 2, 3. Biased orbit curvature and overlap:", normal, overlap)
    for n in (10, 100, 1000):
        # Both signs have half the indicated probability.
        weights = np.array([n**-3, 1-n**-3])
        levels = np.array([n, np.sqrt((1-1/n)/(1-n**-3))])
        np.testing.assert_allclose(weights @ levels**2, 1.)
        assert abs(weights @ np.cos(levels*np.pi/2)) < 1/n
        assert weights @ levels**4 >= n


def initial_rays():
    """The same scalar profile on two latitudes gives different ray fields."""
    values = np.array([0.3, -0.3])  # p(x) at x = ±π/2
    fidelities = []
    for theta in (np.pi/2, np.pi/4):
        s = np.sin(theta)
        states = np.array([[np.cos(theta/2), np.sin(theta/2)*np.exp(2j*p/s)]
                           for p in values])
        fidelity = abs(np.vdot(*states))**2
        expected = 1-s**2*np.sin((values[0]-values[1])/s)**2
        np.testing.assert_allclose(fidelity, expected, atol=1e-15, rtol=0)
        fidelities.append(float(fidelity))
    assert fidelities[1] > fidelities[0]+0.03
    print("Initial two-point fidelities on equator and latitude:", fidelities)


def periodic(target, points):
    """Integrate the two ray coordinates. Recompute Ricci from the metric alone."""
    x = np.arange(points)*(2*np.pi/points)
    modes = np.fft.fftfreq(points, 1/points)
    eps, g = 0.3, 0.8

    def dx(u, order=1):
        return np.fft.ifft(np.fft.fft(u)*(1j*modes)**order).real

    def rates(t, data):
        phi, p, chi, c, gauge = data.reshape(5, points)
        a = np.sin(target+2*chi)/np.sin(target)
        da = 2*np.cos(target+2*chi)/np.sin(target)
        px, cx = dx(phi), dx(chi)
        pt = dx(phi, 2)-p/t-2*da/a*(c*p-cx*px)
        ct = dx(chi, 2)-c/t+a*da*(p**2-px**2)
        gt = 2*g**2*t*(c**2+cx**2+a**2*(p**2+px**2))
        return np.stack([p, pt, c, ct, gt]).ravel()

    init = np.zeros((5, points))
    init[0] = eps*np.sin(x)
    sol = solve_ivp(rates, (1., 1.11), init.ravel(), method="DOP853",
                    max_step=0.002, rtol=3e-13, atol=1e-14, dense_output=True)
    assert sol.success

    def fields(t):
        return sol.sol(t).reshape(5, points)

    out = []
    for t in (1.01, 1.02, 1.05, 1.10):
        phi, p, chi, c, gauge = fields(t)
        a = np.sin(target+2*chi)/np.sin(target)
        px, cx = dx(phi), dx(chi)
        d = 0.0005
        # Independent fourth-order metric derivatives in areal time.
        m2, m1, p1, p2 = [fields(t+i*d)[4] for i in (-2, -1, 1, 2)]
        gt = (m2-8*m1+8*p1-p2)/(12*d)
        gtt = (-m2+16*m1-30*gauge+16*p1-p2)/(12*d*d)
        delta = (dx(gauge, 2)-gtt)/4
        rtt, rxx = gt/(4*t)+delta, gt/(4*t)-delta
        rtx = dx(gauge)/(4*t)
        residual = max(abs(np.r_[rtt-g**2*(c**2+a**2*p**2),
                                 rxx-g**2*(cx**2+a**2*px**2),
                                 rtx-g**2*(c*cx+a**2*p*px)]))
        det = (rtt*rxx-rtx**2)[0]
        matter = (g**4*a**2*(c*px-p*cx)**2)[0]
        out.append([chi[0], gauge[0], det, matter/(t-1)**2, residual])
    return np.array(out)


def curvature():
    reference = periodic(np.pi/2, 33)
    biased = periodic(np.pi/4, 33)
    finer = periodic(np.pi/4, 65)
    np.testing.assert_allclose(biased[:, :4], finer[:, :4], rtol=0, atol=3e-10)
    assert max(np.max(r[:, -1]) for r in (reference, biased, finer)) < 2e-9
    assert np.max(abs(reference[:, 2])) < 1e-10
    assert np.min(biased[:, 2]) > 1e-7
    assert abs(biased[-1, 1]-reference[-1, 1]) > 1e-8
    coefficient = 0.8**4*4*0.3**6
    extrapolated = 2*biased[0, 3]-biased[1, 3]
    assert abs(extrapolated-coefficient) < 0.001*coefficient
    print("Biased ray: radial / metric / Ricci minor / scaled source / residual", biased)
    print("Equator and latitude at t=1.1:", reference[-1, 1], biased[-1, 1])
    print("Predicted and extrapolated coefficients:", coefficient, extrapolated)


if __name__ == "__main__":
    physical_loops()
    inactive_ports()
    direct_tests()
    sharpness()
    histories()
    initial_rays()
    curvature()
