"""Appendix C.3. Pulse phases and projective Fisher information."""

from itertools import product

import numpy as np


def finite_phase():
    """One Pauli row, n rows per copy. No mean-field substitution.

    Compute the mixed phase of J sin(a.bar_sigma) and J sin(b.bar_sigma)
    by taking powers of the one-row overlaps of the ordered rotations.
    """
    from scipy.linalg import expm

    pauli = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
    a = np.array([0.7, 0.2, -0.3])
    b = np.array([0.1, -0.4, 0.8])
    state = np.array([1, 0.5+0.6j])
    state /= np.linalg.norm(state)
    r = np.einsum("i,aij,j->a", state.conj(), pauli, state).real
    n = 3
    limit = 2/n*np.dot(np.cross(a, b), r)*np.cos(a @ r)*np.cos(b @ r)
    errors = []
    for J in (2, 8, 32, 128):
        def rotation(v):
            return expm(1j*np.einsum("a,aij->ij", v, pauli)/(n*J))
        def overlap(u, v):
            return (state.conj() @ u @ v @ state)**(n*J)
        comm = 0j
        for i, j in product((1, -1), repeat=2):
            u, v = rotation(i*a), rotation(j*b)
            comm -= i*j*(overlap(u, v)-overlap(v, u))/4
        measured = J*comm/1j
        errors.append(float(abs(measured-limit)))
    print("Finite product phase errors:", errors)
    assert abs(limit) > 0.1 and all(y < 0.4*x for x, y in zip(errors, errors[1:]))


def joint_readout():
    """Build the probability measurement in C.3 for finite pure states."""
    rng = np.random.default_rng(304)
    errors = []
    for n in (3, 8, 16):
        for compatible in (False, True):
            J = 3
            psi = rng.normal(size=n)+1j*rng.normal(size=n)
            psi /= np.linalg.norm(psi)
            ops = rng.normal(size=(2, n, n))+1j*rng.normal(size=(2, n, n))
            H, K = (ops+ops.conj().transpose(0, 2, 1))/2
            if compatible:
                K = H @ H
            velocity = np.stack([-1j*op @ psi/np.sqrt(J) for op in (H, K)], axis=1)
            tangents = velocity-np.outer(psi, psi.conj() @ velocity)
            basis, R = np.linalg.qr(np.column_stack((psi, tangents)), mode="complete")
            assert np.min(abs(R.diagonal())) > 1e-8
            # A real reflection with first row (1,...,1)/sqrt(n).
            v = np.eye(n)[0]-np.ones(n)/np.sqrt(n)
            measurement = basis @ (np.eye(n)-2*np.outer(v, v)/(v @ v))
            amplitudes = measurement.conj().T @ psi
            prob = abs(amplitudes)**2
            dp = 2*(amplitudes.conj()[:, None]*(measurement.conj().T @ velocity)).real
            information = (dp**2/prob[:, None]).sum(axis=0)
            optimal = 4*(abs(tangents)**2).sum(axis=0)
            assert np.allclose(prob, 1/n) and np.isclose(information[0], optimal[0])
            phase = (psi.conj() @ (H @ K-K @ H) @ psi/(1j*J)).real
            assert abs(phase) < 1e-12 if compatible else abs(phase) > 1e-4
            errors.append(abs(optimal[0]*(optimal[1]-information[1])-4*phase**2))
    print("Fisher information and phase identity, maximum error:", max(errors))
    assert max(errors) < 1e-9


def common_basis():
    """One positive-probability basis for five pulses, including dependent columns."""
    rng = np.random.default_rng(173)
    k = 5
    first = np.eye(k+1)[0]
    direction = first-np.ones(k+1)/np.sqrt(k+1)
    mix = np.eye(k+1)-2*np.outer(direction, direction)/(direction @ direction)
    psi = mix @ first
    assert np.min(psi) > 0
    a, b = rng.normal(size=(2, k, k-1))
    # A fixed complex change of coordinates conceals the nearly real tangents.
    unitary, _ = np.linalg.qr(rng.normal(size=(k, k))+1j*rng.normal(size=(k, k)))
    losses = []
    for scale in (1., 4., 16., 64.):
        v = unitary @ (scale*a+1j*b/scale**2)
        v = np.column_stack([v, v[:, 0]+v[:, 1]])
        G = v.conj().T @ v
        left, _, right = np.linalg.svd(v)
        tangents = mix[:, 1:] @ (left @ right).conj().T @ v
        probs = psi**2
        slopes = 2*psi[:, None]*tangents.real
        info = np.sum(slopes**2/probs[:, None], axis=0)
        loss = 4*G.diagonal().real-info
        bound = 2*np.sqrt(k)*np.linalg.norm(2*G.imag)
        assert loss.min() >= -1e-9 and loss.sum() <= bound+1e-9
        np.testing.assert_allclose(loss.sum(), 4*np.linalg.norm(tangents.imag)**2,
                                   atol=1e-9)
        losses.append(loss.sum())
    print("Five-pulse absolute Fisher losses:", np.array(losses))
    assert 0 < losses[-1] < losses[0]/1000


def unweighted_loss():
    """Unbounded sensitivity lets the absolute loss vanish at fixed phase."""
    psi = np.ones(3)/np.sqrt(3)
    e1 = np.array([1., -1., 0.])/np.sqrt(2)
    e2 = np.array([1., 1., -2.])/np.sqrt(6)
    np.testing.assert_allclose(np.stack((psi, e1, e2)) @ np.stack((psi, e1, e2)).T,
                               np.eye(3), atol=1e-15)
    losses = []
    for t in (1, 10, 100, 1000):
        v = np.column_stack((t*e1, t*e2+1j*e1/(2*t)))
        np.testing.assert_allclose(psi @ v, 0, atol=1e-12)
        phase = 2*np.vdot(v[:, 0], v[:, 1]).imag
        # Avoid subtracting two O(t²) information values to obtain an O(t⁻²) loss.
        loss = 4*np.sum(v.imag**2)
        sensitivity = 4*np.vdot(v[:, 0], v[:, 0]).real
        np.testing.assert_allclose([loss, phase, sensitivity*loss], [t**-2, 1, 4],
                                   atol=0, rtol=1e-13)
        losses.append(loss)
    print("Absolute losses at phase one and weighted loss four:", np.array(losses))


if __name__ == "__main__":
    finite_phase()
    joint_readout()
    common_basis()
    unweighted_loss()
