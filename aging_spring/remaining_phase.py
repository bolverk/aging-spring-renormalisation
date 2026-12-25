"""Remaining-phase formulation: verification/assimilation of two further
AI-assisted efforts on Strogatz's aging-spring challenge.

Attribution: the remaining-phase coordinate z(t)=int_t^inf omega, centre
z(T)=1, width Delta_z=T/(pL) with L=eps*T^p/2, universal layer
X_ss+e^{-2s}X=0 and t_sharp=T-Delta_z*ln(j01)+O(Delta_z/L) formulation
checked here is from (i) a ChatGPT effort shared at
https://chatgpt.com/s/cx_6b2df25898bc8191b29150092d6b3723 (manuscript
inaccessible to us; claims as extracted from the share) and (ii) a Grok
effort by Yev Marusenko,
https://generalized-aging-spring-renormalization-hlpu.pages.grok.bot/
(page readable only as summary). No text/code copied; formulas restated
for verification, all code ours. Most content duplicates Leander's sharp
threshold (sharp_threshold.py) in different variables; the clarifying
contributions are the z-coordinate centre and the Delta convention below.

Delta conventions (the 0.184 vs 0.37 reconciliation):
  Delta_L  Leander: 1/omega(T_L), T_L balance time mu=1/2.
  Delta_z  here:    T/(pL), T centre z(T)=1 (mu(T)~1).
As eps->0, omega(T)~omega(T_L)/2, so Delta_z/Delta_L -> 2. Hence the
Krisner-Troy improvement (t*_KT-t_sharp)/Delta_z -> |z0|/2 = 0.18433,
while /Delta_L -> |z0| = 0.36866. Both are correct; neither contradicts
Leander. At p=1 both ratios are exact for every eps.
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from . import numerics as num
from . import sharp_threshold as st


def centre(eps, p):
    """Centre T with remaining phase z(T)=1, L, Delta_z, prediction."""
    T = num.t_remaining_phase(eps, p, 1.0)
    L = eps * T**p / 2
    Dz = T / (p * L)
    bal = st.balance(eps, p)
    return {"T": T, "L": L, "Delta_z": Dz,
            "t_sharp_pred": T - Dz * np.log(st.J),
            "mu_T": float(num.mu(T, eps, p)),
            "omega_T_Delta_z": float(num.omega(T, eps, p) * Dz),
            "Delta_L": bal["Delta"], "T_L": bal["T"],
            "Delta_ratio": Dz / bal["Delta"]}


def table_eps005():
    """eps=0.05, p=0.5,1,1.25,2: zeros, t_sharp, v (exact, via B
    Wronskian), remaining-phase prediction and KT gap in both units."""
    rows = []
    for p in (0.5, 1.0, 1.25, 2.0):
        eps = 0.05
        c = centre(eps, p)
        sharp = st.t_sharp(eps, p)
        r = st.release_from_rest(eps, p)
        kt = num.t_star_kt(eps, p)
        rows.append({
            "p": p, "eps": eps, "N": r["n_zeros"],
            "Phi_inf_over_pi": num.total_phase(eps, p) / np.pi,
            "t_sharp": sharp, "v": r["v"],
            "T_z1": c["T"], "L": c["L"], "Delta_z": c["Delta_z"],
            "Delta_ratio": c["Delta_ratio"],
            "t_sharp_pred_z": c["t_sharp_pred"],
            "err_over_Delta_z": (sharp - c["t_sharp_pred"]) / c["Delta_z"],
            "err_times_L_over_Delta_z":
                (sharp - c["t_sharp_pred"]) / c["Delta_z"] * c["L"],
            "kt_gap_over_Delta_z": (kt - sharp) / c["Delta_z"],
            "kt_gap_over_Delta_L": (kt - sharp) / c["Delta_L"],
        })
    return rows


def error_scaling_z(p=2.0, eps_list=(5e-2, 1e-2, 1e-3, 1e-4)):
    """Claim t_sharp=T-Delta_z ln(j01)+O(Delta_z/L): err*L/Delta_z O(1)."""
    rows = []
    for eps in eps_list:
        c = centre(eps, p)
        err = (st.t_sharp(eps, p) - c["t_sharp_pred"]) / c["Delta_z"]
        rows.append({"p": p, "eps": eps, "L": c["L"],
                     "err_over_Delta_z": err,
                     "err_times_L": err * c["L"],
                     "Delta_ratio": c["Delta_ratio"],
                     "kt_gap_over_Delta_z":
                         (num.t_star_kt(eps, p) - st.t_sharp(eps, p))
                         / c["Delta_z"]})
    return rows


def prufer_zero_count(eps, p):
    """Exact zero count (release from rest) via Pruefer angle.

    x=r sin(theta), x'=r cos(theta) gives
    theta'=cos^2(theta)+k(t) sin^2(theta)>0, theta(0)=pi/2; zeros are
    theta=m*pi, m>=1. This is exact but tautological (integrating theta
    is equivalent to integrating x); in particular N=ceil(Phi_inf/pi)
    is NOT exact at moderate eps (counterexamples in notebook)."""
    t_end = num.t_remaining_phase(eps, p, 1e-6)
    sol = solve_ivp(
        lambda t, y: [np.cos(y[0])**2
                      + np.exp(-eps * t**p) * np.sin(y[0])**2],
        [0.0, t_end], [np.pi / 2], method="DOP853",
        rtol=1e-11, atol=1e-13)
    theta_inf = float(sol.y[0, -1])  # tail < remaining phase ~1e-6
    n = int(np.ceil(theta_inf / np.pi)) - 1
    return {"theta_inf": theta_inf, "N_prufer": n,
            "Phi_inf_over_pi": num.total_phase(eps, p) / np.pi,
            "ceil_Phi_over_pi": int(np.ceil(num.total_phase(eps, p)
                                            / np.pi))}


def bounded_spacing(p=1.25, eps_lo=0.01, eps_hi=0.25, n_scan=60):
    """eps values where B(0)=0 (bounded release-from-rest case), and
    spacing of z(0)=Phi_inf between successive such eps. Claim checked:
    spacing -> pi as eps->0; it is not exactly pi at finite eps
    (p=1: Phi_inf are J0 zeros, spacing <pi; p=1.25: spacing >pi)."""
    epss = np.logspace(np.log10(eps_lo), np.log10(eps_hi), n_scan)
    vals = [st.bounded_B(float(e), p)[0].y[0, -1] for e in epss]
    roots = []
    for i in range(n_scan - 1):
        if vals[i] * vals[i + 1] < 0:
            r = brentq(lambda e: st.bounded_B(e, p)[0].y[0, -1],
                       epss[i], epss[i + 1], xtol=1e-11)
            roots.append({"eps": float(r),
                          "z0_phase": float(num.total_phase(r, p))})
    roots.sort(key=lambda d: d["z0_phase"])
    for i in range(1, len(roots)):
        roots[i]["spacing"] = roots[i]["z0_phase"] - roots[i-1]["z0_phase"]
    return roots
