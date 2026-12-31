"""Select the gravitational coefficients with free scalar modes (section 2).

Work in units of the scalar speed. The normalized exchange includes
the tensor pole with its trial speed, even at the first boost.
"""

import sympy as sp


A, B, D, g, Q = sp.symbols("A B D g Q", nonzero=True)
rho, x, y, j, u, v, w, z = sp.symbols("rho x y j u v w z")
s = rho / (2 * B * Q**2)
pi = sp.Matrix([[j, x, y], [x, 0, 0], [y, 0, 0]]) / (2 * Q)
h = sp.diag(0, s, s)
energy = (A * sp.trace(pi**2) + D * sp.trace(pi)**2
          + B * Q**2 * (sp.trace(h**2) - sp.trace(h)**2) / 4 - u * s / 2)
reduced = sp.expand(Q**2 * energy)
eta = sp.diag(-1, 1, 1, 1)


def scalar_exchange(p, r):
    """Coefficient of the difference phase, with unit complex amplitudes."""
    assert p.dot(eta*p) == r.dot(eta*r) == 0
    k = p-r
    nu, q = k[0], k[3]
    assert k[1] == k[2] == 0 and q**2 > nu**2
    T = p*r.T + r*p.T - eta*(p.dot(eta*r))
    assert (T*eta*k).is_zero_matrix
    block = T[1:3, 1:3]
    tt = block-sp.eye(2)*sp.trace(block)/2
    instant = reduced.subs({rho: T[0, 0], x: T[0, 1], y: T[0, 2],
                            j: T[0, 3], u: sp.trace(block)})/q**2
    return sp.trace(tt**2)/(4*(B*q**2-nu**2/A))-instant


def boost(pair, axis):
    matrix = sp.eye(4)
    matrix[0, 0] = matrix[axis, axis] = sp.Rational(5, 3)
    matrix[axis, 0] = matrix[0, axis] = sp.Rational(4, 3)
    assert matrix.T*eta*matrix == eta
    return tuple(matrix*p for p in pair)


pair = (sp.Matrix([9, 0, 0, 9]), sp.Matrix([9, 0, 0, -9]))
base = scalar_exchange(*pair)
pair = boost(pair, 1)
first = scalar_exchange(*pair)
pair = boost(pair, 3)
second = scalar_exchange(*pair)
dx = sp.factor(first-base)
assert sp.simplify(dx-200*(1/B-A)) == 0
speed, = sp.solve(dx, B)
assert speed == 1/A
dz = sp.factor((second-first).subs(B, speed))
assert sp.expand(dz+sp.Rational(512, 9)*(A+2*D)) == 0
trace, = sp.solve(dz, D)
solution = {A: 2*g**2, B: speed.subs(A, 2*g**2), D: trace.subs(A, 2*g**2)}
assert solution == {A: 2*g**2, B: 1/(2*g**2), D: -g**2}
print("Scalar pair, transverse and longitudinal changes:", dx, dz)


# Sufficiency for any conserved source, with Q scaled to one.
stress = sp.Matrix([[rho, z*rho, x, y], [z*rho, z**2*rho, z*x, z*y],
                    [x, z*x, u/2+v, w], [y, z*y, w, u/2-v]])
assert sp.Matrix([[-z, 1, 0, 0]]) * stress == sp.zeros(1, 4)
mixed = eta * stress
kernel = sp.trace(mixed**2) - sp.trace(mixed)**2 / 2
radiative = g**2 * (v**2 + w**2) / (1 - z**2)
action = radiative - reduced.subs(solution).subs(j, z*rho)
assert sp.cancel(2 * (1-z**2) * action - g**2 * kernel) == 0
print("Conserved exchange checked for six free real stress components.")
