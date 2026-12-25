"""Numerical integration and scaling diagnostics for x''+exp(-eps t^p)x=0.

Three distinct late/early time scales are kept separate throughout:
  t_naive ~ eps^(-1/(p+1))   breakdown of naive perturbation (secular term O(1))
  t_star                      Krisner-Troy threshold: integral condition below
  t_mu1                       mu(t)=|omega'|/omega^2 = 1 (WKB adiabaticity lost)
t_star < t_mu1: Laplace asymptotics give I(t) ~ 1/(4 mu(t)^2), so the
Krisner-Troy condition I=1 corresponds to mu ~ 1/2, not mu = 1.
"""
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
    """WKB small parameter |omega'|/omega^2.

    For p<1, mu -> inf as t->0 (singular derivative of t^p): WKB is not
    valid in an initial layer; mu then dips to a minimum and rises,
    crossing 1 twice. The late crossing is the freeze-out estimate.
    """
    return eps * p * t**(p-1) / 2 * np.exp(eps * t**p / 2)


def _log_mu(t, eps, p):
    return np.log(eps*p/2) + (p-1)*np.log(t) + eps*t**p/2


def t_naive(eps, p):
    """Naive perturbation breakdown: eps*t^(p+1) ~ 1."""
    return eps**(-1/(p+1))


def t_stiffness(eps, p):
    """eps t^p = 1: stiffness fallen to e^-1, omega to e^-1/2."""
    return eps**(-1/p)


def mu_crossings(eps, p, level=1.0):
    """All t>0 with mu(t)=level, found by a log-grid scan + brentq.

    For p>=1 mu is increasing (one crossing); for p<1 mu diverges at
    t=0, dips, and rises (generically two crossings).
    """
    lo, hi = 1e-10, max(10.0, 10*t_stiffness(eps, p))
    while _log_mu(hi, eps, p) < np.log(level):
        hi *= 4
    ts = np.logspace(np.log10(lo), np.log10(hi), 4000)
    f = _log_mu(ts, eps, p) - np.log(level)
    roots = []
    for i in np.where(f[:-1]*f[1:] < 0)[0]:
        roots.append(brentq(lambda tt: _log_mu(tt, eps, p)-np.log(level),
                            ts[i], ts[i+1]))
    return roots


def t_mu1(eps, p):
    """Late solution of mu(t)=1: WKB adiabaticity-loss estimate.

    This is NOT the Krisner-Troy threshold t_star (which sits at
    mu ~ 1/2); see t_star. For p<1 the early mu=1 crossing (initial
    layer) is discarded and the late crossing returned.
    """
    roots = mu_crossings(eps, p, 1.0)
    if not roots:
        raise ValueError(f"no mu=1 crossing for eps={eps}, p={p}")
    return roots[-1]


# Krisner-Troy threshold alias: t*_KT, to distinguish from
# Leander's sharp threshold t_sharp (sharp_threshold.py).
t_star_kt = None  # set after t_star definition below

# Backwards-compatible alias (deprecated name; it conflated scales).
t_wkb_breakdown = t_mu1


def kt_integral(t, eps, p):
    """I(t) = int_t^inf exp(-eps*eta^p) (eta - t) deta, exact closed form.

    Via upper incomplete gammas:
      int_t^inf e^{-eps eta^p} eta deta = Gamma(2/p)/p eps^(-2/p) Q(2/p, eps t^p)
      int_t^inf e^{-eps eta^p} deta     = Gamma(1/p)/p eps^(-1/p) Q(1/p, eps t^p)
    with Q the regularised upper incomplete gamma (scipy gammaincc).
    No quadrature is involved. I is strictly decreasing, I(0)>0, I->0.
    """
    i1 = gamma(2/p)/p * eps**(-2/p) * gammaincc(2/p, eps*t**p)
    i0 = gamma(1/p)/p * eps**(-1/p) * gammaincc(1/p, eps*t**p)
    return i1 - t*i0


def t_star(eps, p):
    """Krisner-Troy freeze-out threshold: I(t_star) = 1 (exact integral
    above, solved by brentq on log I). A zero after t_star forces
    eventual monotonic escape (Krisner-Troy). Laplace asymptotics
    I ~ 1/(4 mu^2) put mu(t_star) ~ 1/2 (exactly 1/2 for p=1), so
    t_star is earlier than t_mu1. Leading-log estimate, valid only
    as eps->0 (do not use quantitatively at moderate eps):
        t_star ~ ((2/(p eps)) log(1/eps))^(1/p).
    """
    if kt_integral(0.0, eps, p) <= 1.0:
        return 0.0
    hi = max(10.0, 10*t_stiffness(eps, p))
    while kt_integral(hi, eps, p) > 1.0:
        hi *= 4
    return brentq(lambda tt: np.log(kt_integral(tt, eps, p)), 0.0, hi)


def t_star_leading_log(eps, p):
    """Leading-log asymptotics of t_star as eps->0; NOT quantitative
    at moderate eps (log-log and constant terms are large, esp. p<1)."""
    return ((2/(p*eps)) * np.log(1/eps))**(1/p)


def t_remaining_phase(eps, p, target=1.0):
    """Time when only `target` radians of phase remain, ever.
    mu=1 corresponds roughly to target=1 (exactly for p=1, where
    mu * remaining_phase == 1 identically); t_star has ~2 rad left."""
    return brentq(lambda tt: remaining_phase(tt, eps, p) - target, 1e-12, 1e12)


def integrate(eps, p, y0=(1.0, 0.0), t_end=None, events=False):
    if t_end is None:
        t_end = 2.5 * t_mu1(eps, p) + 50
    ev = None
    if events:
        def zero_event(tt, y):
            return y[0]
        zero_event.terminal = False
        zero_event.direction = 0
        ev = [zero_event]
    sol = solve_ivp(lambda tt, y: [y[1], -np.exp(-eps * tt**p) * y[0]],
                    [0, t_end], y0, rtol=1e-10, atol=1e-12,
                    dense_output=True, method='DOP853', events=ev)
    return sol


def zeros_and_slope(eps, p, y0=(1.0, 0.0)):
    """Zeros from solve_ivp event detection (internal root-finding on
    the dense output), not grid sign changes."""
    sol = integrate(eps, p, y0, events=True)
    zeros = sol.t_events[0]
    zeros = zeros[zeros > 0]
    return {"n_zeros": len(zeros),
            "last_zero": float(zeros[-1]) if len(zeros) else np.nan,
            "asymptotic_slope": float(sol.y[1, -1]),
            "x_end": float(sol.y[0, -1]), "t_end": float(sol.t[-1])}


def sweep(cases=((0.5,0.3),(0.5,0.1),(1.0,0.1),(1.0,0.03),(1.0,0.01),(2.0,0.1),(2.0,0.03),(2.0,0.01))):
    rows = []
    for p, eps in cases:
        z = zeros_and_slope(eps, p)
        ts, tm = t_star(eps, p), t_mu1(eps, p)
        rows.append({
            "p": p, "eps": eps,
            "Phi_inf_over_pi": total_phase(eps, p)/np.pi,
            "n_zeros": z["n_zeros"], "last_zero": z["last_zero"],
            "t_naive": t_naive(eps, p),
            "t_stiffness": t_stiffness(eps, p),
            "t_star": ts, "t_mu1": tm,
            "last_zero_over_t_star": z["last_zero"]/ts,
            "last_zero_over_t_mu1": z["last_zero"]/tm,
            "t_phase1": t_remaining_phase(eps, p),
            "slope": z["asymptotic_slope"]})
    return rows


def bounded_solution(eps, p):
    """Find IC combination with zero asymptotic slope (bounded solution).

    Integrate basis ICs (1,0) and (0,1); asymptotic slope is linear in
    ICs, so one combination kills it. Convergence in t_end is checked
    by recomputing the combination at 1.6x the horizon; the finite-time
    slope is reported as an approximation, with its drift.
    """
    def slopes(t_end):
        s1 = integrate(eps, p, (1.0, 0.0), t_end=t_end).y[1, -1]
        s2 = integrate(eps, p, (0.0, 1.0), t_end=t_end).y[1, -1]
        return s1, s2
    t_end = 2.5 * t_mu1(eps, p) + 50
    s1, s2 = slopes(t_end)
    if abs(s2) < 1e-12:
        raise ValueError(f"basis slope s2={s2:.3e} too small to normalise a=1")
    a, b = 1.0, -s1/s2
    s1b, s2b = slopes(1.6*t_end)
    if abs(s2b) < 1e-12:
        raise ValueError(f"basis slope s2={s2b:.3e} too small at longer horizon")
    b_long = -s1b/s2b
    chk = zeros_and_slope(eps, p, (a, b))
    return {"a": a, "b": float(b), "b_longer_horizon": float(b_long),
            "b_drift": float(abs(b_long-b)),
            "slope_check": chk["asymptotic_slope"],
            "x_limit_approx": chk["x_end"], "n_zeros": chk["n_zeros"]}


def wkb_envelope_error(eps, p):
    """Max relative error of WKB amplitude vs numerical extrema,
    restricted to mu<0.1 (adiabatic regime). Returns NaN error with
    n_extrema reported if fewer than 3 extrema lie in the window
    (e.g. p=2, eps=0.01 has only ~2: the estimate is then meaningless).
    """
    sol = integrate(eps, p)
    ts = np.linspace(0.1, sol.t[-1], 400_000)
    xs, vs = sol.sol(ts)
    idx = np.where(vs[:-1] * vs[1:] < 0)[0]
    # refine extremum times by brentq on v(t) (dense output)
    t_ext = np.array([brentq(lambda tt: sol.sol(tt)[1], ts[i], ts[i+1])
                      for i in idx])
    x_ext = np.abs(sol.sol(t_ext)[0]) if len(t_ext) else np.array([])
    keep = mu(t_ext, eps, p) < 0.1
    if keep.sum() < 3:
        return {"n_extrema": int(keep.sum()), "max_rel_err": float("nan"),
                "t_last_extremum_used": float(t_ext[keep][-1]) if keep.any() else float("nan"),
                "note": "fewer than 3 extrema with mu<0.1; error not meaningful"}
    amp = omega(t_ext, eps, p)**-0.5
    scale = x_ext[keep][0] / amp[keep][0]
    rel = np.abs(x_ext[keep] - scale*amp[keep]) / x_ext[keep]
    return {"n_extrema": int(keep.sum()), "max_rel_err": float(rel.max()),
            "t_last_extremum_used": float(t_ext[keep][-1])}


t_star_kt = t_star
