"""Numerical integration and scaling diagnostics for x''+exp(-eps t^p)x=0."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import gamma, gammaincc


def omega(t, eps, p):
    return np.exp(-eps * np.asarray(t, dtype=float)**p / 2)


def total_phase(eps, p):
    """Phi(inf) = Gamma(1/p)/p * (2/eps)^(1/p)."""
    return gamma(1/p) / p * (2/eps)**(1/p)


def remaining_phase(t, eps, p):
    """Phi(inf)-Phi(t) via regularised upper incomplete gamma."""
    return total_phase(eps, p) * gammaincc(1/p, eps * t**p / 2)


def mu(t, eps, p):
    """WKB small parameter |omega'|/omega^2."""
    return eps * p * t**(p-1) / 2 * np.exp(eps * t**p / 2)


def t_stiffness(eps, p):
    """eps t^p = 1: stiffness fallen to e^-1, omega to e^-1/2."""
    return eps**(-1/p)


def t_wkb_breakdown(eps, p):
    """mu(t)=1 (searched above the stiffness time, where mu is increasing
    for the eps used here; for p<1 mu diverges at t=0, an artefact of the
    singular derivative of t^p, not of the dynamics)."""
    lo = t_stiffness(eps, p)
    f = lambda tt: np.log(eps*p/2)+(p-1)*np.log(tt)+eps*tt**p/2
    hi = lo*2
    while f(hi) < 0:
        hi *= 2
    return brentq(f, lo, hi)


def t_remaining_phase(eps, p, target=1.0):
    """Time when only `target` radians of phase remain, ever."""
    return brentq(lambda tt: remaining_phase(tt, eps, p) - target, 1e-12, 1e10)


def integrate(eps, p, y0=(1.0, 0.0), t_end=None):
    if t_end is None:
        t_end = 2.5 * t_wkb_breakdown(eps, p) + 50
    sol = solve_ivp(lambda tt, y: [y[1], -np.exp(-eps * tt**p) * y[0]],
                    [0, t_end], y0, rtol=1e-10, atol=1e-12,
                    dense_output=True, method='DOP853')
    return sol


def zeros_and_slope(eps, p, y0=(1.0, 0.0)):
    sol = integrate(eps, p, y0)
    ts = np.linspace(0, sol.t[-1], 400_000)
    xs = sol.sol(ts)[0]
    idx = np.where(xs[:-1] * xs[1:] < 0)[0]
    zeros = ts[idx] - xs[idx] * (ts[idx+1]-ts[idx]) / (xs[idx+1]-xs[idx])
    return {"n_zeros": len(zeros),
            "last_zero": float(zeros[-1]) if len(zeros) else np.nan,
            "asymptotic_slope": float(sol.y[1, -1]),
            "x_end": float(sol.y[0, -1]), "t_end": float(sol.t[-1])}


def sweep(cases=((0.5,0.3),(0.5,0.1),(1.0,0.1),(1.0,0.03),(1.0,0.01),(2.0,0.1),(2.0,0.03),(2.0,0.01))):
    rows = []
    for p, eps in cases:
        if True:
            z = zeros_and_slope(eps, p)
            rows.append({
                "p": p, "eps": eps,
                "Phi_inf_over_pi": total_phase(eps, p)/np.pi,
                "n_zeros": z["n_zeros"], "last_zero": z["last_zero"],
                "t_stiffness": t_stiffness(eps, p),
                "t_mu1": t_wkb_breakdown(eps, p),
                "t_phase1": t_remaining_phase(eps, p),
                "slope": z["asymptotic_slope"]})
    return rows


def bounded_solution(eps, p):
    """Find IC combination with zero asymptotic slope (bounded solution).

    Integrate basis ICs (1,0) and (0,1); asymptotic slope is linear in ICs,
    so one combination kills it. Returns combo coefficients and check.
    """
    s1 = integrate(eps, p, (1.0, 0.0)).y[1, -1]
    s2 = integrate(eps, p, (0.0, 1.0)).y[1, -1]
    # x = a*x1 + b*x2, slope a*s1+b*s2=0, normalise a=1
    a, b = 1.0, -s1/s2
    chk = zeros_and_slope(eps, p, (a, b))
    return {"a": a, "b": float(b), "slope_check": chk["asymptotic_slope"],
            "x_limit_approx": chk["x_end"], "n_zeros": chk["n_zeros"]}


def wkb_envelope_error(eps, p):
    """Max relative error of WKB amplitude vs numerical extrema,
    restricted to mu<0.1 (adiabatic regime)."""
    sol = integrate(eps, p)
    ts = np.linspace(0.1, sol.t[-1], 400_000)
    xs, vs = sol.sol(ts)
    idx = np.where(vs[:-1] * vs[1:] < 0)[0]
    t_ext, x_ext = ts[idx], np.abs(xs[idx])
    keep = mu(t_ext, eps, p) < 0.1
    # WKB amplitude normalised at first kept extremum
    amp = omega(t_ext, eps, p)**-0.5
    scale = x_ext[keep][0] / amp[keep][0]
    rel = np.abs(x_ext[keep] - scale*amp[keep]) / x_ext[keep]
    return {"n_extrema": int(keep.sum()), "max_rel_err": float(rel.max()),
            "t_last_extremum_used": float(t_ext[keep][-1])}
