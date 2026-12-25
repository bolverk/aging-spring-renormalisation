"""Reproduction/verification of Leander's sharp-threshold results.

Attribution: the sharp threshold t*_sharp, Bessel inner layer, velocity
formula, ordering reversal and large-p snap results reproduced here are
from Corey Leander (GitHub coreyman317), "When does an aging spring stop
oscillating? Renormalization and the transition to free motion"
(25 Dec 2026), https://github.com/coreyman317/aging-spring
That paper discloses multi-model AI authorship (Claude, GPT-6.3 Astra,
Gemini 4 Neon, prompted by the author) and no peer review. Its repo
contains only the PDF and LaTeX source, with no licence file; no text or
code is copied here -- formulas are restated for verification and all
code below is ours. Our role is independent reproduction, not origination.

Notation (distinguishing the two thresholds):
  t_star_kt    Krisner-Troy sufficient threshold, M(t)=1 (numerics.t_star)
  t_sharp      Leander's sharp threshold: last zero of bounded solution B,
               B(inf)=1. No solution crosses twice after t_sharp; every
               unbounded solution crosses exactly once after it.
  T            balance time h(T)=omega(T), h=eps p t^(p-1) (mu(T)=1/2)
  U=eps T^p, Delta=1/omega(T), sigma=(1-1/p)/U
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import gamma, j0, j1, jn_zeros, y0

from . import numerics as num

J = float(jn_zeros(0, 1)[0])                 # first zero of J0
Z0 = -2.0 * np.log(J / 2.0)                  # its location in z
M_CONST = 1.0 + float(np.euler_gamma)        # m = 1 + gamma
C_STAR = (Z0**2 + 4*Z0 + 8)/2 - 2/(J**2 * j1(J)**2)


def balance(eps, p):
    """Balance time T (largest root of h=omega) and layer parameters.

    With U=eps T^p the balance equation is U/2 + a log U = log(R/p),
    a=1-1/p, R=eps^(-1/p). For p<1 (a<0) it has two roots; the larger
    is T (the smaller is the initial-layer root)."""
    R = eps**(-1/p)
    a = 1 - 1/p
    f = lambda U: U/2 + a*np.log(U) - np.log(R/p)
    Us = np.logspace(-8, 8, 40000)
    fv = Us/2 + a*np.log(Us) - np.log(R/p)
    idx = np.where(fv[:-1]*fv[1:] < 0)[0]
    if len(idx) == 0:
        raise ValueError(f"no balance root for eps={eps}, p={p}")
    i = idx[-1]
    U = brentq(f, Us[i], Us[i+1], xtol=1e-14)
    T = R * U**(1/p)
    kappa = np.exp(-U/2)
    return {"R": R, "a": a, "U": U, "T": T, "kappa": kappa,
            "Delta": 1/kappa, "sigma": a/U}


def _k(t, eps, p):
    t=np.maximum(np.asarray(t,dtype=float),0.0)
    return np.exp(-eps*t**p)


def bounded_B(eps, p, z_end=40.0, rtol=1e-11):
    """Bounded solution B (B(inf)=1, B'(inf)=0) by backward integration
    from t_end=T+z_end*Delta with B=1, B'=0 (tail error ~M(t_end),
    exponentially small in z_end). Returns sol (dense output, defined
    on [0,t_end] via sol.sol), its positive zeros, balance dict."""
    bal = balance(eps, p)
    t_end = bal["T"] + z_end*bal["Delta"]

    def ev(t, y):
        return y[0]
    ev.terminal = False
    sol = solve_ivp(lambda t, y: [y[1], -_k(t, eps, p)*y[0]],
                    [t_end, 0.0], [1.0, 0.0], method="DOP853",
                    rtol=rtol, atol=1e-13, dense_output=True, events=ev)
    zeros = np.sort(sol.t_events[0][sol.t_events[0] > 0])
    return sol, zeros, bal


def t_sharp(eps, p):
    """Last zero of B (None if B has no positive zero)."""
    _, zeros, _ = bounded_B(eps, p)
    return float(zeros[-1]) if len(zeros) else None


def t_sharp_predicted(eps, p):
    """Leander Thm 1.1(ii): T + Delta [z0 - c* sigma + O(U^-2)]."""
    b = balance(eps, p)
    return b["T"] + b["Delta"]*(Z0 - C_STAR*b["sigma"])


def velocity_exact(eps, p, alpha=1.0, beta=0.0):
    """Limiting velocity v = B(0) beta - B'(0) alpha (Wronskian)."""
    sol, _, _ = bounded_B(eps, p)
    B0, Bp0 = sol.y[:, -1]
    return float(B0*beta - Bp0*alpha)


def velocity_predicted(eps, p, theta=0.0):
    """Leander Thm 1.1(iii) for unit data (cos theta, -sin theta)."""
    b = balance(eps, p)
    return float(-np.sqrt(b["kappa"]/np.pi) * (1 + M_CONST*b["sigma"]) *
                 np.sin(num.total_phase(eps, p) - np.pi/4
                        + np.pi*b["sigma"]/2 + theta))


def release_from_rest(eps, p):
    """Forward integration (1,0): zero count, last zero, limiting
    velocity/intercept. Intercept from x - v t at a late time where
    k is negligible; if v and intercept have opposite signs the last
    zero is -intercept/v (used for the reversal example, where direct
    integration to ~1e7 is wasteful)."""
    solB, _, bal = bounded_B(eps, p)
    B0, Bp0 = solB.y[:, -1]
    v = float(-Bp0)
    t_end = bal["T"] + 40*bal["Delta"]

    def ev(t, y):
        return y[0]
    ev.terminal = False
    sol = solve_ivp(lambda t, y: [y[1], -_k(t, eps, p)*y[0]],
                    [0.0, t_end], [1.0, 0.0], method="DOP853",
                    rtol=1e-11, atol=1e-13, dense_output=True, events=ev)
    zeros = np.sort(sol.t_events[0][sol.t_events[0] > 0])
    intercept = float(sol.y[0, -1] - v*t_end)
    last = float(zeros[-1]) if len(zeros) else np.nan
    # A further crossing after t_end iff intercept and v oppose.
    if v != 0 and intercept*v < 0 and -intercept/v > t_end:
        last = -intercept/v
        n = len(zeros) + 1
    else:
        n = len(zeros)
    return {"n_zeros": int(n), "last_zero": float(last), "v": v,
            "intercept": intercept, "B0": float(B0), "Bp0": float(Bp0),
            "V": float(np.hypot(B0, Bp0))}


# Leander Table 1 (release from rest): p, eps, sigma, T, t_sharp,
# t_sharp predicted, last zero, N, Phi_inf/pi, v, v predicted.
LEANDER_TABLE1 = [
    (0.50, 0.05, -0.052, 148814.0, 144892.9, 144763.4, 207153.8, 1019, 1018.59, -0.00350, -0.00349),
    (0.75, 0.05, -0.033, 1186.18, 1138.83, 1139.05, 1384.35, 52, 51.85, 0.0414, 0.0414),
    (1.00, 0.05, 0.0, 119.83, 112.46, 112.46, 153.99, 13, 12.73, -0.1260, -0.1260),
    (1.25, 0.05, 0.052, 32.04, 29.03, 28.84, 44.16, 6, 5.67, 0.2267, 0.2323),
    (1.50, 0.01, 0.077, 57.40, 53.17, 52.78, 64.54, 10, 9.83, 0.1962, 0.1993),
    (2.00, 1e-6, 0.049, 3180.44, 3109.45, 3106.57, 3246.23, 399, 398.94, -0.0378, -0.0377),
    (2.00, 0.01, 0.212, 15.36, 13.40, 12.75, 15.18, 4, 3.99, 0.2296, 0.1948),
    (3.00, 0.001, 0.392, 11.94, 10.27, 9.19, 14.91, 4, 3.58, 0.4592, 0.5947),
]


def reproduce_table1():
    rows = []
    for (p, eps, sig, T, ts, tsp, last, N, phipi, v, vp) in LEANDER_TABLE1:
        bal = balance(eps, p)
        sharp = t_sharp(eps, p)
        r = release_from_rest(eps, p)
        rows.append({
            "p": p, "eps": eps, "sigma": bal["sigma"], "sigma_theirs": sig,
            "T": bal["T"], "T_theirs": T,
            "t_sharp": sharp, "t_sharp_theirs": ts,
            "t_sharp_pred": t_sharp_predicted(eps, p), "pred_theirs": tsp,
            "err_over_Delta": (sharp - t_sharp_predicted(eps, p))/bal["Delta"],
            "U": bal["U"],
            "last_zero": r["last_zero"], "last_theirs": last,
            "N": r["n_zeros"], "N_theirs": N,
            "Phi_inf_over_pi": num.total_phase(eps, p)/np.pi,
            "v": r["v"], "v_theirs": v,
            "v_pred": velocity_predicted(eps, p), "v_pred_theirs": vp,
            "t_star_kt": num.t_star(eps, p),
            "kt_gap_over_Delta": (num.t_star(eps, p) - sharp)/bal["Delta"],
        })
    return rows


def error_scaling(p=2.0, eps_list=(1e-2, 1e-3, 1e-4, 1e-5, 1e-6)):
    """Sharp-threshold error in layer units vs U: claim O(U^-2)."""
    rows = []
    for eps in eps_list:
        bal = balance(eps, p)
        err = (t_sharp(eps, p) - t_sharp_predicted(eps, p))/bal["Delta"]
        rows.append({"p": p, "eps": eps, "U": bal["U"],
                     "err_over_Delta": err, "err_times_U2": err*bal["U"]**2})
    return rows


def reversal_check():
    """Leander Sec. 8: (1,0), p=0.5 vs 1.25, eps straddling a bounded
    p=1.25 case. Returns rows for both eps values."""
    rows = []
    for eps in (0.05532086, 0.05532088):
        for p in (0.5, 1.25):
            r = release_from_rest(eps, p)
            rows.append({"eps": eps, "p": p, "N": r["n_zeros"],
                         "last_zero": r["last_zero"], "v": r["v"],
                         "intercept": r["intercept"]})
    return rows


def layer_profile(eps, p, zmax=8.0, n=400):
    """B in layer variable z=(t-T)/Delta vs J0(s)+sigma b(z), s=2e^-z/2."""
    sol, _, bal = bounded_B(eps, p)
    z = np.linspace(-3, zmax, n)
    t = bal["T"] + bal["Delta"]*z
    B = sol.sol(t)[0]
    s = 2*np.exp(-z/2)
    b = ((np.euler_gamma - z/2)*j0(s) - np.pi/2*y0(s)
         + (z**2 + 4*z + 8)/4 * s*j1(s))
    return {"z": z, "B": B, "J0": j0(s), "approx": j0(s) + bal["sigma"]*b,
            "bal": bal}


def snap_V(R, p):
    """Max limiting speed V=sqrt(B(0)^2+B'(0)^2) for k=exp(-(t/R)^p),
    B bounded normalised B(inf)=1, by backward integration.
    Leander Prop. (snap): V^2=E[B(tau)^2]<=1, tau Weibull;
    V = 1 - Var(tau)/2 + O((R/p)^4) for p>=1, R/p small."""
    t_end = R * (60.0)**(1/p) if p < 60 else R*1.5
    t_end = max(t_end, R + 30*R/p)
    sol = solve_ivp(
        lambda t, y: [y[1], -np.exp(-(t/R)**p)*y[0]],
        [t_end, 0.0], [1.0, 0.0], method="DOP853",
        rtol=1e-11, atol=1e-13, dense_output=True)
    B0, Bp0 = sol.y[:, -1]
    var = R**2 * (gamma(1 + 2/p) - gamma(1 + 1/p)**2)
    return {"R": R, "p": p, "V": float(np.hypot(B0, Bp0)),
            "var_tau": float(var), "V_snap_approx": float(1 - var/2)}
