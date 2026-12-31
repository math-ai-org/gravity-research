"""Section 2.2 and Appendix F. Reconstruct the action from transport order.

The two complex overlaps are evaluated by determinants. The metric
connection and the canonical Hamiltonian enter only as reference values.
"""

from itertools import combinations, permutations, product

import numpy as np
from scipy.linalg import expm

from spin_extension import BASIS, ETA, hamiltonian, lagrangian


PAULI = np.array([np.eye(2), [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
SINGLET = np.array([0., 1., -1., 0.])/np.sqrt(2)
E = np.eye(64).reshape(64, 4, 4, 4)  # basis, direction, output, input
TRACE = np.einsum("riab,ab->ir", E, np.eye(4))


def singlet(frame):
    Q = np.einsum("ia,amn->imn", frame, PAULI)
    return -np.array([[SINGLET @ np.kron(a, b) @ SINGLET for b in Q] for a in Q]).real


def frame_tests():
    """Isotropic two-spin reference and the invariant slots of both readings."""
    import sympy as sp
    tensor = sum(np.kron(s, s) for s in PAULI[1:])
    rho = (np.eye(4)-tensor)/4
    np.testing.assert_allclose(rho, np.outer(SINGLET, SINGLET), atol=1e-15)
    np.testing.assert_allclose(np.linalg.eigvalsh((np.eye(4)+tensor/3)/4),
                               [0., 1/3, 1/3, 1/3], atol=1e-15)
    # Independent sign flips leave the diagonal scalar slots and, for
    # antisymmetric last indices, two distinct pairs of repeated indices.
    labels = range(4)
    boost = sp.eye(4)
    boost[0, 0] = boost[1, 1] = sp.Rational(5, 3)
    boost[0, 1] = boost[1, 0] = sp.Rational(4, 3)
    tests = [sp.eye(4).extract([0, *p], labels) for p in permutations((1, 2, 3))]
    tests.append(boost)
    eta = sp.diag(-1, 1, 1, 1)
    for matrix in tests:
        assert matrix.T*eta*matrix == eta

    def coefficient(M, slot, row):
        i, j, a, b = slot
        k, l, c, d = row
        return M[i, k]*M[j, l]*(M[a, c]*M[b, d]-M[a, d]*M[b, c])

    rows = [(i, j, a, b) for i, j in product(labels, repeat=2)
            for a, b in combinations(labels, 2)]
    slots = [(i, j, a, b) for i, j, a, b in rows if {i, j} == {a, b}]
    constraints = sp.Matrix([[coefficient(M, s, r)-int(s == r) for s in slots]
                             for M in tests for r in rows])
    pair = sp.Matrix([eta[i, a]*eta[j, b]-eta[i, b]*eta[j, a] for i, j, a, b in slots])
    assert constraints.rank() == len(slots)-1 and (constraints*pair).is_zero_matrix
    scalar = sp.Matrix([[M[i, k]*M[i, l]-int(i == k == l) for i in labels]
                        for M in tests for k, l in product(labels, repeat=2)])
    assert scalar.rank() == 3 and (scalar*sp.Matrix([-1, 1, 1, 1])).is_zero_matrix
    print("Finite frame tests: scalar and order responses each have one free coefficient.")


def weak_scalar():
    """Measure the quadratic response, then allow a product of two readings."""
    u = np.array([0.7, 0.24, -0.31, 0.56])
    Q = np.einsum("i,ijk->jk", u, PAULI)
    X = np.kron(PAULI[1], np.kron(Q, np.eye(2)))
    Y = np.kron(PAULI[2], np.kron(np.eye(2), Q))
    psi = np.kron([1., 0.], SINGLET)

    def phase(s):
        rx, ry = expm(0.5j*s*X), expm(0.5j*s*Y)
        return np.angle(psi @ ry @ rx @ ry.conj().T @ rx.conj().T @ psi)

    errors = []
    for m in (16, 64, 256, 1024):
        s = 1/np.sqrt(2*m)
        errors.append(abs(m*(phase(s)+phase(-s))+u @ ETA @ u/2))
    ratios = np.array(errors[1:])/errors[:-1]
    assert np.all((0.24 < ratios) & (ratios < 0.26))
    print("Weak scalar phase errors:", np.array(errors))

    pair = np.kron(SINGLET, SINGLET)

    def scalar(velocity, weight):
        reading = np.kron(velocity*PAULI[0], velocity*PAULI[0])
        return (SINGLET @ reading @ SINGLET/2
                + weight*(pair @ np.kron(reading, reading) @ pair))

    for weight, expected in [(0., 1/2), (1/8, 7/8)]:
        momentum = scalar(1+1e-20j, weight).imag/1e-20
        np.testing.assert_allclose(momentum-scalar(1., weight), expected, atol=1e-14)


def closed_steps():
    """Compare the full second coefficient with the signed areas of the path."""
    rng = np.random.default_rng(412)
    T = rng.integers(-4, 5, (4, 4, 4))
    for _ in range(64):
        second = rng.integers(-4, 5, (4, 4, 4))
        steps = rng.permutation(list(product(range(4), (-1, 1)))*2)
        first, result, area = np.zeros((3, 4, 4), dtype=int)
        displacement = np.zeros(4, dtype=int)
        for i, sign in steps:
            quadratic = second[i] if sign == 1 else T[i] @ T[i]-second[i]
            result += quadratic+sign*first @ T[i]
            first += sign*T[i]
            area[:, i] += sign*displacement
            displacement[i] += sign
        predicted = sum(area[i, j]*(T[i] @ T[j]-T[j] @ T[i])
                        for i, j in combinations(range(4), 2))
        assert not first.any() and np.array_equal(result, predicted)


def density_matrix(g):
    return np.sqrt(-np.linalg.det(g))*np.linalg.inv(g)


def slots(g, dg):
    inv = np.linalg.inv(g)
    D = density_matrix(g)
    tr = np.einsum("ab,iba->i", inv, dg)
    return (tr[:, None, None]*D/2-inv @ dg @ D)


def linear_terms(dD):
    W = np.einsum("jbj->b", dD)
    b = -np.einsum("ibj,rjib->r", dD, E)+np.einsum("b,riib->r", W, E)
    return W, b


def cross(D, A, B):
    """Bilinear part D^(bj)[A_i,B_j]^i_b, with independent batch axes."""
    return (np.einsum("bj,riic,sjcb->rs", D, A, B, optimize=True)
            - np.einsum("bj,rjic,sicb->rs", D, A, B, optimize=True))


def transport_system(D):
    mixed = cross(D, E, E)
    hessian = mixed+mixed.T
    return np.block([[hessian, TRACE.T], [TRACE, np.zeros((4, 4))]])


# Remove only the fixed four scalar shifts of the transport matrices.
COMPLEMENT = np.linalg.qr(TRACE.T, mode="complete")[0][:, 4:]


def overlap_response(H):
    """Restrict the form once. The common register normalization cancels."""
    R = COMPLEMENT.T @ H @ COMPLEMENT
    sign, log_abs = np.linalg.slogdet(R)
    assert sign != 0

    def read(b):
        # Projection alone would silently discard a source along the kernel.
        if np.max(abs(TRACE @ b)) > 1e-12*max(1., np.linalg.norm(b)):
            raise ValueError("source couples to a scalar shift")
        d = COMPLEMENT.T @ b
        marked, log_marked = np.linalg.slogdet(R-1j*np.outer(d, d))
        return (marked/sign*np.exp(log_marked-log_abs)).imag/2

    return read


def origin_test():
    """Check the shift law on the range and its obstruction off the range."""
    rng = np.random.default_rng(407)
    metric = ETA+np.einsum("i,ijk->jk", rng.normal(scale=0.08, size=10), BASIS)
    H = transport_system(density_matrix(metric))[:64, :64]
    read = overlap_response(H)
    source = H @ rng.normal(size=64)
    np.testing.assert_allclose(read(np.zeros(64)), 0, atol=1e-14)
    errors = []
    for shift in [*TRACE, rng.normal(size=64)]:
        moved = source-H @ shift
        offset = (shift @ H/2-source) @ shift
        errors.append(abs(read(moved)+offset-read(source)))
    assert max(errors) < 1e-10
    # b = a in the kernel leaves the source unchanged but adds -||a||².
    a = TRACE[0]
    np.testing.assert_allclose(H @ a, 0, atol=1e-14)
    np.testing.assert_allclose((a @ H/2-a) @ a, -4, atol=1e-14)
    try:
        read(a)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a source outside the range of H")
    print("Max origin shift error:", max(errors), "Off-range offset: -4")


def finite_register():
    """Check the overlap construction directly on three labels and a flag."""
    alt = np.zeros((3, 3, 3))
    for p in permutations(range(3)):
        alt[p] = np.linalg.det(np.eye(3)[list(p)])/np.sqrt(6)
    R = np.array([[2., 1., -1.], [1., 3., 0.], [-1., 0., -2.]])
    b = np.array([0.7, -0.2, 0.9])
    amplitudes = []
    for mark in (0, 1):
        M = (R-1j*mark*np.outer(b, b))/6
        L, values, Vt = np.linalg.svd(M)
        diagonal, complement = np.diag(values), np.diag(np.sqrt(1-values**2))
        dilation = np.block([[L @ diagonal @ Vt, L @ complement],
                             [complement @ Vt, -diagonal]])
        np.testing.assert_allclose(dilation @ dilation.conj().T, np.eye(6), atol=2e-14)
        psi = np.zeros((6, 6, 6))
        psi[:3, :3, :3] = alt
        amplitudes.append(np.einsum("abc,ai,bj,ck,ijk", psi, dilation, dilation, dilation, psi))
        np.testing.assert_allclose(amplitudes[-1], np.linalg.det(M), atol=2e-14)
    np.testing.assert_allclose((amplitudes[1]/amplitudes[0]).imag/2,
                               -b @ np.linalg.solve(R, b)/2, atol=1e-13)
    print("Three-register interference agrees with the indefinite stationary form.")


def stationary(D, dD, scalar, coupling, system=None):
    if system is None:
        system = transport_system(D)
    W, source = linear_terms(dD)
    solution = np.linalg.solve(system, np.r_[-source, np.zeros(4)])
    assert abs(solution[64:]).max() < 2e-11
    A = solution[:64].reshape(4, 4, 4)
    clock = W @ np.linalg.solve(D, W)
    value = (source @ solution[:64]-clock)/(4*coupling**2) - scalar @ D @ scalar/2
    return value, A


def independent_transport():
    rng = np.random.default_rng(9812)
    errors = []
    for _ in range(24):
        frame = np.eye(4)+0.09*rng.normal(size=(4, 4))
        inv = singlet(frame)
        np.testing.assert_allclose(inv, frame @ ETA @ frame.T, atol=2e-15)
        g = np.linalg.inv(inv)
        assert inv[0, 0] < 0 and np.linalg.eigvalsh(g[1:, 1:]).min() > 0
        D = density_matrix(g)
        derivatives = rng.normal(size=(4, 11))
        dg = np.einsum("ia,ars->irs", derivatives[:, :10], BASIS)
        dD = slots(g, dg)
        coupling = rng.uniform(0.4, 1.6)
        system = transport_system(D)
        assert np.linalg.matrix_rank(system[:64, :64]) == 60
        assert np.linalg.matrix_rank(system) == 68
        np.testing.assert_allclose(system[:64, :64] @ TRACE.T, 0, atol=2e-14)
        value, A = stationary(D, dD, derivatives[:, 10], coupling, system)
        # Reference quantities only, after solving for all matrix entries.
        terms = dg+dg.swapaxes(0, 1)-dg.transpose(1, 2, 0)
        gamma = np.einsum("al,ijl->iaj", inv, terms)/2
        expected = gamma-gamma.trace(axis1=1, axis2=2)[:, None, None]*np.eye(4)/4
        fields = np.r_[np.einsum("aij,ij->a", BASIS, g-ETA), 0.]
        ref = lagrangian(fields, derivatives, coupling)
        _, b = linear_terms(dD)
        measured = overlap_response(system[:64, :64])(b)
        target = (b @ A.ravel())/2
        errors.append([np.max(abs(A-expected)), abs(value-ref), abs(measured-target)])
    print("Max transport, density and determinant errors:", np.max(errors, axis=0))
    assert np.max(errors) < 2e-11


def finite_order():
    """Check the two actual orders and summation by parts, with spatial differences."""
    n = 9
    rng = np.random.default_rng(71)
    A = rng.normal(size=(n, 4, 4, 4))
    g = ETA+np.einsum("na,aij->nij", rng.normal(scale=0.08, size=(n, 10)), BASIS)
    D = np.stack([density_matrix(m) for m in g])

    # Exact differentiation of the trigonometric interpolant on the circle.
    k = np.fft.fftfreq(n, 1/n)

    def diff(z, i):
        if i != 1:
            return np.zeros_like(z)
        modes = np.fft.fft(z, axis=0)
        return np.fft.ifft(1j*k[:, None, None]*modes, axis=0).real

    def transfer(z, i):
        return z+diff(z, i)+A[:, i] @ z

    z = np.tile(np.eye(4), (n, 1, 1))
    raw = 0.
    for i, j in product(range(4), repeat=2):
        order = transfer(transfer(z, j), i)-transfer(transfer(z, i), j)
        raw += np.sum(D[:, :, j]*order[:, i, :])
    dD = np.stack([diff(D, i) for i in range(4)], axis=1)
    source = (-np.einsum("nibj,njib->n", dD, A)
              + np.einsum("njbj,niib->n", dD, A))
    integrated = source.sum()+sum(cross(d, a[None], a[None])[0, 0] for d, a in zip(D, A))
    np.testing.assert_allclose(raw, integrated, rtol=1e-12, atol=1e-12)
    print("Discrete order difference and integrated action error:", abs(raw-integrated))


def legendre_test():
    """Recover the velocity Hessian by polarization on 32 unconstrained jets."""
    rng = np.random.default_rng(8914)
    errors = []
    eye = np.eye(11)
    for _ in range(32):
        fields = rng.normal(0, 0.06, 11)
        metric = ETA+np.einsum("i,iab->ab", fields[:10], BASIS)
        assert np.linalg.eigvalsh(metric[1:, 1:]).min() > 0 and np.linalg.inv(metric)[0, 0] < 0
        D = density_matrix(metric)
        H = transport_system(D)[:64, :64]
        assert np.linalg.matrix_rank(H) == 60
        read = overlap_response(H)
        g = rng.uniform(0.35, 1.35)
        p = rng.normal(0, 0.11, 11)
        space = rng.normal(0, 0.12, (3, 11))

        def action(velocity):
            derivatives = np.vstack((velocity, space))
            dD = slots(metric, np.einsum("ia,ars->irs", derivatives[:, :10], BASIS))
            W, b = linear_terms(dD)
            scalar = derivatives[:, 10]
            return (2*read(b)-W @ np.linalg.solve(D, W))/(4*g*g)-scalar @ D @ scalar/2

        plus = np.array([action(v) for v in eye])
        minus = np.array([action(-v) for v in eye])
        pairs = np.array([[action(v+w) for w in eye] for v in eye])
        hessian = pairs-plus[:, None]-plus[None, :]+action(np.zeros(11))
        velocity = np.linalg.solve(hessian, p-(plus-minus)/2)
        energy = p @ velocity-action(velocity)
        # Compare only after inverting the independently measured quadratic form.
        reference, vel_ref = hamiltonian(fields, p, space, g)
        errors.append([abs(energy-reference), np.max(abs(velocity-vel_ref))])
    print("32 jets, max energy and velocity errors:", np.max(errors, axis=0))
    assert np.max(errors) < 1e-9


if __name__ == "__main__":
    frame_tests()
    weak_scalar()
    closed_steps()
    finite_order()
    origin_test()
    finite_register()
    independent_transport()
    legendre_test()
