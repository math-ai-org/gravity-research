"""Single-row encoding and local harmonic Hamiltonian.

The ten independent entries of the spacetime metric use the orthonormal
Frobenius basis. The last pair is the canonically normalized scalar.
Arrays of derivatives are indexed by spacetime direction first.
"""

import numpy as np


ETA = np.diag([-1., 1., 1., 1.])


def symmetric_basis():
    units = np.eye(16).reshape(4, 4, 4, 4)
    return np.array([(units[i, j] + units[j, i])/np.sqrt(2*(1+(i == j)))
                     for i in range(4) for j in range(i, 4)])


BASIS = symmetric_basis()


def row_chart(n, frequency, g):
    """One real nonzero mode. First pairs are scalar and the two TT modes.

    The row coordinates use orthonormalized tangent vectors of the actual
    preparation and eight extra directions in the record space.
    """
    h = 1/n
    if not 0 < h*frequency < 1 or g == 0:
        raise ValueError("singular calibration")
    scales = np.array([1, 2*g, 2*g])
    T = np.zeros((14, 22), complex)
    for i, scale in enumerate(scales):
        T[i, i] = 1/(np.sqrt(2)*scale)
        T[i, i+11] = 1j*h*scale/np.sqrt(2)
        T[i+3, i+11] = scale*np.sqrt(frequency**-2-h*h)/np.sqrt(2)
    T[6:, 3:11] = np.sqrt(h/2)*np.eye(8)
    T[6:, 14:22] = 1j*np.sqrt(h/2)*np.eye(8)
    return T


def encode(T, z):
    w = T @ z
    if np.linalg.norm(w) >= 1:
        raise ValueError("outside the row chart")
    return np.r_[np.sqrt(1-np.vdot(w, w).real), w]


def decode(T, rho, n):
    """Read the row through coherences with the reference word."""
    w = rho[1:, 0]/np.sqrt(rho[0, 0].real)
    q, p = np.split((T.conj().T @ w).imag, 2)
    return 2*n*np.r_[-p, q]


def inverse_metric(fields):
    metric = ETA + np.einsum("...a,aij->...ij", fields[..., :10], BASIS)
    return metric, np.linalg.inv(metric), np.sqrt(-np.linalg.det(metric))


def density(metric, dg, dphi, g):
    """First-derivative Lagrangian, with fixed zero harmonic source."""
    inv = np.linalg.inv(metric)
    vol = np.sqrt(-np.linalg.det(metric))
    terms = dg + dg.swapaxes(-3, -2) - np.moveaxis(dg, -3, -1)
    gamma = 0.5*np.einsum("...al,...ijl->...aij", inv, terms)
    C = np.einsum("...ij,...aij->...a", inv, gamma)
    G = (np.einsum("...ab,...cad,...dbc->...", inv, gamma, gamma)
         - np.einsum("...c,...dcd->...", C, gamma)
         - 0.5*np.einsum("...ab,...a,...b->...", metric, C, C))
    matter = np.einsum("...ab,...a,...b->...", inv, dphi, dphi)
    return vol*(G/(2*g*g) - matter/2)


def lagrangian(fields, derivatives, g):
    metric, _, _ = inverse_metric(fields)
    dg = np.einsum("...da,aij->...dij", derivatives[..., :10], BASIS)
    return density(metric, dg, derivatives[..., 10], g)


def velocity_matrix(fields, g):
    """Exact Hessian of the Lagrangian in the eleven time derivatives."""
    _, inv, volume = inverse_metric(fields)
    raised = np.einsum("...ij,ajk->...aik", inv, BASIS)
    tr = np.trace(raised, axis1=-2, axis2=-1)
    block = (np.einsum("...aij,...bji->...ab", raised, raised)
             - 0.5*tr[..., :, None]*tr[..., None, :])
    matrix = np.zeros((*fields.shape[:-1], 11, 11), dtype=fields.dtype)
    matrix[..., :10, :10] = block/(4*g*g)
    matrix[..., 10, 10] = 1
    return -(volume*inv[..., 0, 0])[..., None, None]*matrix


def momentum(fields, derivatives, g):
    eps = 1e-18
    return np.stack([lagrangian(fields, derivatives+1j*eps*np.eye(4)[:, :1]*d, g).imag/eps
                     for d in np.eye(11)], axis=-1)


def hamiltonian(fields, momenta, space, g):
    """Return H and the corresponding velocities for real data."""
    derivatives = np.concatenate((np.zeros_like(space[..., :1, :]), space), axis=-2)
    shift = momentum(fields, derivatives, g)
    velocity = np.linalg.solve(velocity_matrix(fields, g), (momenta-shift)[..., None])[..., 0]
    derivatives[..., 0, :] = velocity
    energy = (momenta*velocity).sum(axis=-1) - lagrangian(fields, derivatives, g)
    return energy, velocity


def rhs_1d(fields, momenta, g, cutoff):
    """Periodic x dependence, all eleven pairs. Use smooth spectral filtering.

    The finite quadrature here approximates the integral in the paper.
    Increase the grid at fixed cutoff to check quadrature errors separately.
    """
    k = np.fft.fftfreq(len(fields), 1/len(fields))
    u = np.clip(abs(k)/cutoff-1, 0, 1)
    taper = np.zeros_like(u)
    mid = (0 < u) & (u < 1)
    taper[u == 0] = 1
    taper[mid] = 1/(1+np.exp(np.clip(1/(1-u[mid])-1/u[mid], -500, 500)))

    def apply(x, symbol):
        return np.fft.ifft(np.fft.fft(x, axis=0)*symbol[:, None], axis=0).real

    a, b = apply(fields, taper), apply(momenta, taper)
    space = np.zeros((len(fields), 3, 11))
    space[:, 0] = apply(a, 1j*k)
    energy, v = hamiltonian(a, b, space, g)
    d = np.concatenate((v[:, None], space), axis=1)
    # The Legendre terms cancel when differentiating H at fixed momentum.
    eps = 1e-18
    force = np.empty_like(a)
    for j, unit in enumerate(np.eye(11)):
        da = lagrangian(a+1j*eps*unit, d, g).imag/eps
        dx = lagrangian(a, d+1j*eps*np.eye(4)[:, 1:2]*unit, g).imag/eps
        force[:, j] = da - apply(dx[:, None], 1j*k)[:, 0]
    return apply(v, taper), apply(force, taper), energy.mean()
