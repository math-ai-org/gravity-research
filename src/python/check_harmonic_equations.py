"""Test the action on local harmonic data without imposing field equations.

Generate two derivatives of the densitized inverse metric in the kernels
of the divergence maps. Compare the Euler derivative in all eleven
directions against an independent Ricci and scalar wave calculation.
"""

import numpy as np

from spin_extension import BASIS, ETA, inverse_metric, lagrangian, momentum


def harmonic_jets(rng, size):
    """Indices are ordered as derivative slots followed by field slots."""
    g = ETA+np.einsum("na,aij->nij", rng.normal(scale=0.14, size=(size, 10)), BASIS)
    assert np.min(np.linalg.eigvalsh(g[:, 1:, 1:])) > 0
    inv = np.linalg.inv(g)
    v = np.sqrt(-np.linalg.det(g))[:, None, None]
    # Use symmetric matrices in both the metric and second derivative slots.
    A = BASIS.transpose(2, 1, 0).reshape(4, 40)
    B = np.einsum("aij,bjk->ikab", BASIS, BASIS).reshape(16, 100)

    def kernel(matrix):
        coeff = rng.normal(scale=0.17, size=(size, matrix.shape[1]))
        return coeff-(coeff @ matrix.T) @ np.linalg.solve(matrix @ matrix.T, matrix)

    H1 = np.einsum("nia,ajk->nijk", kernel(A).reshape(size, 4, 10), BASIS)
    H2 = np.einsum("nab,aij,bkl->nijkl", kernel(B).reshape(size, 10, 10), BASIS, BASIS)
    assert abs(np.einsum("niij->nj", H1)).max() < 1e-13
    assert abs(np.einsum("nkiij->nkj", H2)).max() < 1e-13
    # Convert H = volume*g^{-1} back to g = sqrt(-det H)*H^{-1}.
    P = g/v
    dP = -P[:, None] @ H1 @ P[:, None]
    ddP = -(dP[:, :, None] @ H1[:, None] + dP[:, None] @ H1[:, :, None]
            + P[:, None, None] @ H2) @ P[:, None, None]
    l = np.einsum("nab,niba->ni", P, H1)/2
    dl = (np.einsum("niab,njba->nij", dP, H1)+np.einsum("nab,nijba->nij", P, H2))/2
    dg = v[:, None]*(dP+l[:, :, None, None]*P[:, None])
    ddg = v[:, None, None]*(ddP+l[:, :, None, None, None]*dP[:, None]
                           + l[:, None, :, None, None]*dP[:, :, None]
                           + (dl+l[:, :, None]*l[:, None, :])[..., None, None]*P[:, None, None])
    w = np.zeros((size, 11))
    d = rng.normal(scale=0.24, size=(size, 4, 11))
    dd = np.empty((size, 4, 4, 11))
    w[:, :10] = np.einsum("nij,aij->na", g-ETA, BASIS)
    d[:, :, :10] = np.einsum("nijk,ajk->nia", dg, BASIS)
    dd[:, :, :, :10] = np.einsum("nijkl,akl->nija", ddg, BASIS)
    dd[:, :, :, 10] = np.einsum("na,aij->nij", rng.normal(scale=0.22, size=(size, 10)), BASIS)
    np.testing.assert_allclose(inverse_metric(w)[1], inv, atol=1e-13)
    return w, d, dd, inv, dg, ddg


def geometry(inv, dg, ddg, d, dd, coupling):
    """Compute the Ricci tensor from derivatives of the first-kind connection."""
    # Gamma_{a,bc} = (g_{ac,b}+g_{ab,c}-g_{bc,a})/2.
    def connection(t):
        return (np.moveaxis(t, -2, -3)+np.moveaxis(t, -1, -3).swapaxes(-2, -1)-t)/2

    G = np.einsum("nab,nbij->naij", inv, connection(dg))
    derivative = np.einsum("nab,nkbij->nkaij", inv, connection(ddg))
    derivative -= np.einsum("nab,nkbc,ncij->nkaij", inv, dg, G)
    C = np.einsum("nij,naij->na", inv, G)
    dC = (np.einsum("nij,nkaij->nka", inv, derivative)
          - np.einsum("nkij,naij->nka", inv[:, None] @ dg @ inv[:, None], G))
    assert max(abs(C).max(), abs(dC).max()) < 2e-13
    Ric = (np.einsum("naaij->nij", derivative)-np.einsum("njaia->nij", derivative)
           + np.einsum("naab,nbij->nij", G, G)-np.einsum("najb,nbia->nij", G, G))
    phi = d[:, :, 10]
    R = Ric-coupling**2*phi[:, None, :]*phi[:, :, None]
    trace = np.einsum("nij,nij->n", inv, R)
    E = inv @ R @ inv - inv*trace[:, None, None]/2
    metric = -np.einsum("nij,aij->na", E, BASIS)/(2*coupling**2)
    wave = np.einsum("nij,nij->n", inv, dd[:, :, :, 10])
    return np.column_stack((metric, wave))/np.sqrt(-np.linalg.det(inv))[:, None]


def boundary(w, d, inv, dg, coupling):
    """Remove the time boundary functional from the harmonic momentum.

    This is a pointwise check on the gauge slice, with arbitrary constraint
    residuals. The momentum is computed from the implemented spin symbol.
    """
    g, _, _ = inverse_metric(w)
    q, g0 = g[:, 1:, 1:], g[:, 0, 1:]
    iq = np.linalg.inv(q)
    N = 1/np.sqrt(-inv[:, 0, 0])
    r = np.sqrt(np.linalg.det(q))
    shift = np.einsum("nij,nj->ni", iq, g0)
    dq = dg[:, :, 1:, 1:]
    dbeta = np.einsum("nij,ndj->ndi", iq, dg[:, :, 0, 1:]
                      - np.einsum("ndij,nj->ndi", dq, shift))
    div = np.einsum("nii->n", dbeta[:, 1:])
    dN = (-dg[:, :, 0, 0]+np.einsum("ndij,ni,nj->nd", dq, shift, shift)
          + 2*np.einsum("ni,ndi->nd", g0, dbeta))/(2*N[:, None])
    dr = r[:, None]*np.einsum("nij,ndij->nd", iq, dq)/2
    move = dbeta[:, 1:] @ q
    k = (dq[:, 0]-np.einsum("ndij,nd->nij", dq[:, 1:], shift)
         - move-move.swapaxes(1, 2))/(2*N[:, None, None])
    B = 1/(2*coupling**2)
    trace = np.einsum("nij,nij->n", iq, k)
    pi = B*r[:, None, None]*(iq @ k @ iq - trace[:, None, None]*iq)
    b = momentum(w, d, coupling)
    raw = np.einsum("na,aij->nij", b[:, :10], BASIS)
    A = np.concatenate((shift[:, None, :], np.broadcast_to(np.eye(3), q.shape)), axis=1)
    spatial = A.swapaxes(1, 2) @ raw @ A
    lapse = -2*N*raw[:, 0, 0]
    vector = 2*np.einsum("nij,nj->ni", g[:, 1:], raw[:, 0])
    volume_derivative = dr/N[:, None] - r[:, None]*dN/N[:, None]**2
    errors = [
        spatial-pi+(B*r*div/(2*N))[:, None, None]*iq,
        lapse-B*r*div/N**2,
        vector-B*volume_derivative[:, 1:],
        b[:, 10]-r/N*(d[:, 0, 10]-(shift*d[:, 1:, 10]).sum(axis=1)),
    ]
    err = max(abs(value).max() for value in errors)
    print(f"ADM momentum and vanishing gauge momenta, max difference {err:.3g}")
    assert err < 1e-11


def displacement(w, d, dd, dg, coupling, rng):
    """Vary the two-lapse bracket in the six metric and one scalar momenta.

    Terms proportional to the product of lapses cancel before evaluation.
    The other side uses the ordinary coordinate Lie derivatives.
    """
    q = inverse_metric(w)[0][:, 1:, 1:]
    iq = np.linalg.inv(q)
    r = np.sqrt(np.linalg.det(q))
    dq = dg[:, 1:, 1:, 1:]
    diq = -iq[:, None] @ dq @ iq[:, None]
    dr = r[:, None]*np.einsum("nij,naij->na", iq, dq)/2
    G = np.einsum("nal,nijl->naij", iq, dq+dq.swapaxes(1, 2)-np.moveaxis(dq, 1, 3))/2
    B = 1/(2*coupling**2)
    f, g = rng.normal(size=(2, len(q)))
    df, dg2 = rng.normal(size=(2, len(q), 3))
    second = rng.normal(size=(2, len(q), 3, 3))
    ddf, ddg = second + second.swapaxes(-1, -2)

    def normal(f0, df0, ddf0):
        hess = ddf0-np.einsum("naij,na->nij", G, df0)
        trace = np.einsum("nij,nij->n", iq, hess)
        # Lapse derivatives in the curvature variation and full scalar divergence.
        tensor = -B*r[:, None, None]*(iq @ hess @ iq-trace[:, None, None]*iq)
        grad, h = d[:, 1:, 10], dd[:, 1:, 1:, 10]
        scalar = (-np.einsum("ni,nij,nj->n", r[:, None]*df0+f0[:, None]*dr, iq, grad)
                  - f0*r*(np.einsum("niij,nj->n", diq, grad)+np.einsum("nij,nij->n", iq, h)))
        return tensor, scalar

    F, u = normal(f, df, ddf)
    H, v = normal(g, dg2, ddg)
    tensor = g[:, None, None]*F-f[:, None, None]*H
    trace = np.einsum("nij,nij->n", q, tensor)
    delta_q = (2/(B*r))[:, None, None]*(q @ tensor @ q - trace[:, None, None]*q/2)
    delta_phi = (g*u-f*v)/r
    cov = f[:, None]*dg2-g[:, None]*df
    dcov = (df[:, :, None]*dg2[:, None]-dg2[:, :, None]*df[:, None]
            + f[:, None, None]*ddg-g[:, None, None]*ddf)
    X = np.einsum("nij,nj->ni", iq, cov)
    dX = np.einsum("naij,nj->nai", diq, cov)+dcov @ iq
    change = dX @ q
    lie_q = np.einsum("na,naij->nij", X, dq)+change+change.swapaxes(1, 2)
    lie_phi = np.einsum("ni,ni->n", X, d[:, 1:, 10])
    error = max(abs(delta_q-lie_q).max(), abs(delta_phi-lie_phi).max())
    print(f"Common displacement of metric and scalar, max difference {error:.3g}")
    assert error < 1e-10


def variation(w, d, dd, coupling):
    """One complex derivative and exact polarization of the quadratic slots."""
    eps = 1e-18
    def L(a, b):
        return lagrangian(a, b, coupling)
    result = []
    for vec in np.eye(11):
        value = L(w+1j*eps*vec, d).imag/eps
        for mu in range(4):
            # Differentiate the conjugate current along spacetime direction mu.
            a = w+1j*eps*d[:, mu]
            b = d+1j*eps*dd[:, mu]
            change = np.eye(4)[mu, :, None]*vec
            value -= (L(a, b+change)-L(a, b-change)).imag/(2*eps)
        result.append(value)
    return np.stack(result, axis=-1)


if __name__ == "__main__":
    rng = np.random.default_rng(223)
    smearing = np.random.default_rng(224)
    for coupling in (0.4, 1., -1.3):
        w, d, dd, inv, dg, ddg = harmonic_jets(rng, 32)
        ref = geometry(inv, dg, ddg, d, dd, coupling)
        boundary(w, d, inv, dg, coupling)
        displacement(w, d, dd, dg, coupling, smearing)
        computed = variation(w, d, dd, coupling)
        err = abs(ref-computed).max()
        print(f"32 harmonic jets, 11 components, g={coupling}, max residual difference {err:.3g}")
        assert err < 1e-11
