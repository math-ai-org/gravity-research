"""Initial cell variances for Section 3.3 and the normal tests in Appendix J."""

import numpy as np
import sympy as sp

from check_clock_states import G, Modes, pulses, squeeze, taper
from spin_extension import decode, hamiltonian, momentum, row_chart

B = 1 / (2*G**2)


def row_and_curvature():
    """Use the actual row decoder and the independent normal-density routine."""
    M = 4
    n = 8*M + 2
    m = Modes(M, 8*n+1)
    Z = np.zeros(22*m.E.shape[1])
    C = pulses(m, Z, order=0, top=2*M-1)[0][:, ::4]
    np.testing.assert_allclose(C[:, 0], 0, atol=1e-12)
    for k in range(1, 2*M):
        # For this axial mode both transverse diagonal entries are equal.
        grad = C[:, k].reshape(2, -1, 11)
        expected = np.zeros_like(grad)
        expected[0, k, [7, 9]] = -B*k*k*taper(np.array([k]), M)[0]
        np.testing.assert_allclose(grad, expected, atol=2e-12)

        Q = 2*n*np.sin(np.pi*k/n)/48
        T = row_chart(n, Q, G)
        # Row directions for real and imaginary coherences with the reference.
        # The transverse area can occupy any one of the eight T0 slots.
        directions = np.eye(len(T)+1, dtype=complex)[1:]
        slopes = []
        for d in np.vstack((directions, 1j*directions)):
            v = 0.125*d
            v[0] = np.sqrt(1-0.125**2)
            slopes.append(decode(T, np.outer(v, v.conj()), n)[:11]/0.125)
        covariance = np.array(slopes).T @ np.array(slopes)/(4*n)
        np.testing.assert_allclose(covariance[3:, 3:], np.eye(8)/2, atol=1e-13)
        np.testing.assert_allclose(covariance[1, 1], 2*G**2*n/Q**2)
        actual = np.linalg.norm(grad)**2 * covariance[3, 3]
        np.testing.assert_allclose(actual, B**2*k**4*taper(np.array([k]), M)[0]**2)
    print("Flat axial modes: curvature, row normalization and tensor calibration passed.")


def time_density():
    """Harmonic lapse data on Minkowski space, varying at fixed momentum."""
    for lapse, slope in [(1., 0.), (1.13, 0.3), (0.88, -0.15)]:
        w = np.zeros(11)
        w[0] = 1-lapse**2
        d = np.zeros((4, 11))
        d[1, 0] = -2*lapse*slope
        d[0, 1] = -np.sqrt(2)*lapse*slope
        p = momentum(w, d, G)
        outside = np.delete(p, 1)
        np.testing.assert_allclose(outside, 0, atol=1e-13)
        unit = np.zeros((3, 11))
        unit[0, [4, 7, 9]] = 1/np.sqrt(3)
        step = 1e-5
        def energy(s):
            return hamiltonian(w, p, d[1:]+s*unit, G)[0]
        slope_at_p = (energy(step)-energy(-step))/(2*step)
        np.testing.assert_allclose(slope_at_p, -B*slope/(2*np.sqrt(3)), atol=1e-10)
    print("Harmonic time energy: spatial trace derivative at fixed momentum passed.")


def flat_sums(M):
    """Three dimensions, period 2 pi. Group reflected modes in one octant."""
    n = 8*M + 2
    k = np.indices((2*M,)*3).reshape(3, -1)
    k2 = np.sum(k*k, axis=0)
    keep = (k2 > 0) & (k2 < (2*M)**2)
    k, k2 = k[:, keep], k2[keep]
    count = 2**np.count_nonzero(k, axis=0)
    cells = count * np.prod(np.sinc(k/n), axis=0)**2 / n**3
    d2 = 2*B**2*k2**2*taper(np.sqrt(k2), M)**2

    # The squared TT projection of I - kk^T/|k|^2 in the lattice frame
    # is sin(angle)^4/2. The full squared norm is 2.
    direction = np.sin(np.pi*k/n)
    norm2 = np.sum(direction**2, axis=0)
    sin2 = 1-np.sum(direction*k, axis=0)**2/(k2*norm2)
    fraction = sin2**2/4
    Q2 = (2*n/48)**2*norm2
    product = cells @ (d2*((1-fraction)/2 + fraction*2*G**2*n/Q2))
    trace_only = cells @ (d2/3)
    assert trace_only <= product

    b = d2/(1.0+k2)**6
    results = []
    for delta in (0.002*M**-5, M**-14):
        # Include the ten unused pairs per mode and all eleven at zero.
        bound = 4*(count @ (np.sqrt((b+delta)*delta) + 10*delta) + 11*delta)
        assert bound < 1/M
        V = np.sqrt(delta/(b+delta))/2
        results.append(cells @ (d2*V))
        for i in (0, np.argmin(abs(k2-M*M)), -1):
            v, _ = squeeze(np.array([[np.sqrt(b[i])], [0.]]), delta)
            np.testing.assert_allclose(v[0, 0], V[i], rtol=1e-12)
    return product, *results


def scaling():
    cutoffs = np.array([8, 16, 32, 64])
    values = np.array([flat_sums(int(M)) for M in cutoffs])
    print("M   product/M^4   loose/M^4    tight/M")
    for M, (prod, loose, tight) in zip(cutoffs, values):
        print(f"{M:2}  {prod/M**4:12.7f} {loose/M**4:12.7f} {tight/M:12.7f}")
    exponents = np.log2(values[-1]/values[-2])
    np.testing.assert_allclose(exponents, [4, 4, 1], atol=0.14)


def filtered_pairing():
    """Second-order cancellation for a variable coefficient, in one dimension."""
    for M in (4, 8, 16, 32):
        # The basis consists of real sine/cosine pairs including both sides
        # of the cutoff. Multiplication by cos(x) connects adjacent k.
        size = 2*M+1
        k = np.arange(size)
        d = np.diag(-k**2*taper(k, M)**2)
        a = (np.diag(np.ones(size-1), 1)+np.diag(np.ones(size-1), -1))/2
        a[1, 0] = a[0, 1] = 1/np.sqrt(2)
        x = 2*np.pi*np.arange(8*M+2)/(8*M+2)
        cells = np.sqrt(2)*np.cos(np.outer(k, x))*np.sinc(k[:, None]/len(x))/len(x)
        cells[0] /= np.sqrt(2)
        # R=(d² F, a F), one even Fourier block. Pad to include the
        # coefficient's shift outside the band.
        chi = np.diag(taper(k, M))
        W = np.vstack((-np.diag(k**2) @ chi, chi @ a)) @ cells
        pairing = W[:size].T @ W[size:] - W[size:].T @ W[:size]
        np.testing.assert_allclose(pairing, cells.T @ (d@a-a@d) @ cells, atol=1e-12)
        assert 0 < np.linalg.norm(pairing, ord="nuc") <= np.linalg.norm(d@a-a@d, 2)
        assert np.linalg.norm(d@a-a@d, 2) < 10*M
    print("Variable coefficient: filtered symplectic pairing and cell trace bound passed.")


def trace_test():
    """Differentiate scalar curvature at the flat metric along the kinetic velocity."""
    x, eps, lam, t = sp.symbols("x epsilon lambda t", real=True)
    b = 1+eps*sp.sin(x)
    momenta = [1, b, b]
    trace = sum(momenta)
    p2 = 2*(lam*trace**2-1-2*b**2)
    assert sp.expand(sum(p**2 for p in momenta)-lam*trace**2+p2/2) == 0
    # The diagonal metric depends only on the first coordinate.
    metric = [1+2*t*(p-lam*trace) for p in momenta]

    def derivative(i, j, k):
        return sp.diff(metric[j], x) if i == 0 and j == k else 0

    def gamma(i, j, k):
        return (derivative(j, i, k)+derivative(k, i, j)-derivative(i, j, k))/(2*metric[i])

    # At flat data products of Christoffel symbols have no linear term.
    linear = sum(gamma(0, i, i)-gamma(i, i, 0) for i in range(3))
    dR = sp.diff(linear, x, t).subs(t, 0)
    bracket = sp.integrate(sp.sin(x)*dR, (x, 0, 2*sp.pi))/(2*sp.pi)
    assert sp.simplify(bracket-2*eps*(1-2*lam)) == 0
    print("Trace test, bracket of 1 and sin(x):", sp.factor(bracket))


def scalar_test():
    """Matched data in H.4: vary the full density at fixed canonical momentum."""
    y, u, r, q, p = sp.symbols("y u r q p")
    X = q*u**2-y**2
    at = {y: 1, u: 0, r: 1, q: 1, p: 1}
    for extra in (0, X**2*(1+X)**2/8):
        L = -X/2+extra
        H = p*y-r*L
        assert H.subs(at) == sp.Rational(1, 2)
        # H_y=0 removes implicit velocity derivatives in the other slots.
        assert [sp.diff(H, v).subs(at) for v in (y, u, r, q, p)] == [
            0, 0, -sp.Rational(1, 2), 0, 1]
        assert sp.diff(L, y, 2).subs(at) == (2 if extra else 1)
    print("Matched scalar values and first derivatives, velocity Hessians 1 and 2.")


def scale_factor_test():
    """Proper-time derivatives from the homogeneous canonical equations."""
    A, phi, P, p, alpha, mu = sp.symbols("A phi P p alpha mu")
    coords = (A, phi, P, p)
    at = {A: 1, phi: 0, P: -1, p: 1}
    # B=1/12 gives initial expansion rate one. Pull back the barred
    # canonical variables and the lapse before differentiating.
    omega = alpha*phi**3
    bar_A, bar_P = sp.exp(omega)*A, sp.exp(-omega)*P
    bar_p = p-sp.diff(omega, phi)*A*P
    H = sp.exp(omega)*(-bar_P**2/(2*bar_A)+bar_p**2/(2*bar_A**3)+mu*bar_A**3*phi**4)
    field = sp.Matrix([H.diff(P), H.diff(p), -H.diff(A), -H.diff(phi)])
    velocity = field.subs(at)
    jac = field.jacobian(coords).subs(at)
    accel = jac*velocity
    third = (jac*accel)[0] + (velocity.T*sp.hessian(field[0], coords).subs(at)*velocity)[0]
    assert H.subs(at) == 0
    assert velocity == sp.Matrix([1, 1, 1, 0])
    assert accel[0] == -2 and sp.expand(third) == 10-6*alpha
    print("Matched homogeneous data: scale factor derivatives 1, -2, 10 - 6 alpha.")


if __name__ == "__main__":
    row_and_curvature()
    time_density()
    scaling()
    filtered_pairing()
    trace_test()
    scalar_test()
    scale_factor_test()
