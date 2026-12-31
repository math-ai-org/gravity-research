"""Real-time response of matter to a prescribed expanding geometry (lattice note, Section 3).

Free fields with positive norm are evolved mode by mode in conformal time.
Their energy never drops below the instantaneous ground energy, whereas the
Einstein constraint needs a response -6 B H^2 with B > 0.
"""

import numpy as np
from scipy.integrate import solve_ivp
import sympy as sp

RATE = .02


def scale(t):
    """Smooth switch from a static to an expanding scale factor."""
    s = 1/(1+np.exp(-t/20))
    return np.exp(RATE*20*np.log1p(np.exp(t/20))), RATE*s


def oscillator(kind, k, m, t1=60.):
    """Excess over omega/2 for H = (P^2/Z+Z w^2 q^2)/2, at the end and at its minimum."""
    def coefficients(t):
        a, rate = scale(t)
        w2 = k*k+a*a*m*m
        x = a*a*m*m/w2
        Z = {"scalar": a*a, "transverse": 1., "longitudinal": x}[kind]
        log = {"scalar": 2+x, "transverse": x, "longitudinal": 2-x}[kind]*rate
        return Z, np.sqrt(w2), log

    def rhs(t, y):
        Z, w, _ = coefficients(t)
        return [y[2]/Z, y[3]/Z, -Z*w*w*y[0], -Z*w*w*y[1]]

    t0 = -400.
    Z, w, _ = coefficients(t0)
    start = [1/np.sqrt(2*Z*w), 0, 0, -np.sqrt(Z*w/2)]
    sol = solve_ivp(rhs, (t0, t1), start, method="DOP853", rtol=1e-11, atol=1e-13,
                    t_eval=np.linspace(-100, t1, 400))
    excess = []
    for t, y in zip(sol.t, sol.y.T):
        Z, w, log = coefficients(t)
        # A complex mode function gives <q^2> = |q|^2 and <P^2> = |P|^2.
        excess.append(((y[2]**2+y[3]**2)/Z+Z*w*w*(y[0]**2+y[1]**2))/2-w/2)
    return excess[-1], min(excess), log*log/(16*w)


def spinor(k, m, t1=60.):
    """Two-level mode (a m, k), filled negative level."""
    def rhs(t, y):
        a, _ = scale(t)
        u, v = y[0]+1j*y[1], y[2]+1j*y[3]
        du, dv = -1j*(a*m*u+k*v), -1j*(k*u-a*m*v)
        return [du.real, du.imag, dv.real, dv.imag]

    t0 = -400.
    a, _ = scale(t0)
    angle = np.arctan2(k, a*m)
    sol = solve_ivp(rhs, (t0, t1), [-np.sin(angle/2), 0, np.cos(angle/2), 0],
                    method="DOP853", rtol=1e-11, atol=1e-13, t_eval=np.linspace(-100, t1, 400))
    excess = []
    for t, y in zip(sol.t, sol.y.T):
        a, rate = scale(t)
        u, v = y[0]+1j*y[1], y[2]+1j*y[3]
        w = np.hypot(k, a*m)
        excess.append(a*m*(abs(u)**2-abs(v)**2)+2*k*(u.conjugate()*v).real+w)
    turn = k*a*m*rate/w**2
    return excess[-1], min(excess), turn**2/(8*w)


def check_modes():
    worst, low = 0, 0
    for k, m in ((.6, .3), (.5, .15)):
        for run in (*(lambda k, m, q=q: oscillator(q, k, m)
                      for q in ("scalar", "transverse", "longitudinal")), spinor):
            value, least, predicted = run(k, m)
            assert predicted > 0 and value > 0 and least > -1e-9
            worst = max(worst, abs(value/predicted-1))
            low = min(low, least)
    assert worst < .06, worst
    print(f"Real-time response against the adiabatic formula: {worst:.3f}, lowest excess {low:.0e}")


def check_curvature_logarithm():
    """The logarithms agree with the covariant heat coefficients.

    Per comoving mode the response is H^2 s/(16 w), with x = m^2/w^2.
    """
    k, m, x = sp.symbols("k m x", positive=True)
    s = {"scalar": (2+x)**2, "Proca": 2*x**2+(2-x)**2, "Dirac": 4*x*(1-x)}
    heat = {"scalar": sp.Rational(1, 6), "Proca": -sp.Rational(1, 2), "Dirac": sp.Rational(1, 3)}
    w = sp.sqrt(k*k+m*m)
    y = sp.symbols("y", positive=True)
    for name, response in s.items():
        integrand = (k*k/w*response.subs(x, m*m/w**2)).subs(k, 1/y)
        series = sp.series(sp.simplify(integrand*y), y, 0, 4).removeO()
        logarithm = series.coeff(y, 2)
        assert sp.simplify(logarithm-12*heat[name]*m*m) == 0
        assert series.coeff(y, 0) == {"scalar": 4, "Proca": 4, "Dirac": 0}[name]
        assert all(response.subs(x, sp.Rational(j, 10)) >= 0 for j in range(11))
    print("Logarithms match 1/6, -1/2, 1/3. Quadratic parts 4, 4, 0 are nonnegative.")


def check_cranking():
    """Adiabatic mass on homogeneous metric velocities for a scalar lattice."""
    p = 2*np.pi*(np.arange(24)+.5)/24
    s = np.stack(np.meshgrid(*[4*np.sin(p/2)**2]*3, indexing="ij"), -1).reshape(-1, 3)
    w2 = s.sum(1)+.09
    # M = sqrt(q) w and q_ii' = 2 K_i give the logarithmic velocity below.
    def mass(K):
        rate = sum(K)-(s@np.array(K))/w2
        return np.mean(rate**2/(16*np.sqrt(w2)))
    einstein = lambda K: sum(q*q for q in K)-sum(K)**2
    shear, trace = (1, -1, 0), (1, 1, 1)
    assert mass(shear) > 0 and mass(trace) > 0
    assert einstein(shear) == 2 and einstein(trace) == -6
    print(f"Induced mass: shear {mass(shear):.4f}, trace {mass(trace):.4f}. Einstein form: 2, -6")


if __name__ == "__main__":
    check_modes()
    check_curvature_logarithm()
    check_cranking()
