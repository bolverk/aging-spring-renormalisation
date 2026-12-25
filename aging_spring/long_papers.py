"""Reproduction/verification of Christopher D. Long, Papers I-IV.

Attribution: C. D. Long, "aging oscillators" series (25 Dec 2026),
Hexagon 2612.07724v1 (I), 2612.07725v1 (II), 2612.07726v1 (III),
2612.07727v1 (IV); sources at
https://github.com/long-mathematics/aging-oscillators (no licence file).
Provenance stated in the papers: ChatGPT generated the arguments and
most of the manuscript under the contributor's direction, AI-assisted
checks, no human verification or refereeing claimed. No text/code is
copied here; formulas are restated for verification and all code is
ours. Our role is independent checking, not origination, and the
proofs themselves are NOT verified here (numerics/symbolics only).

Paper I notation for omega^2=exp(-eps t^p): m=1/p, lambda=(2/eps)^m,
r solves e^r=lambda*m*r^(m-1) (largest root), T=lambda*r^m, L=e^r.
Note T,L here are Long's centre/width: mu(T)=1 exactly (the
remaining-phase centre of §10, not Leander's balance point) and
L=Delta_z.
"""
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
from scipy.special import gamma, j0, j1, jn_zeros, y0

from . import numerics as num
from . import sharp_threshold as st

J = st.J
# Paper I first-correction constant, two forms (integral = closed form)
C_LONG = 1 - np.log(J) + 0.5*np.log(J)**2 - 1/(2*J**2*j1(J)**2)


def c_long_integral():
    val, _ = quad(lambda u: u*u*np.exp(-2*u)*j0(np.exp(-u))**2,
                  -np.log(J), np.inf, epsabs=1e-13, limit=200)
    return val/(J**2*j1(J)**2)


def long_params(eps, p):
    m = 1.0/p
    lam = (2.0/eps)**m
    f = lambda r: r - np.log(lam*m) - (m-1)*np.log(r)
    rs = np.logspace(-3, 4, 4000)
    fv = np.array([f(r) for r in rs])
    idx = np.where(fv[:-1]*fv[1:] < 0)[0]
    r = brentq(f, rs[idx[-1]], rs[idx[-1]+1], xtol=1e-14)
    T = lam*r**m
    L = np.exp(r)
    return {"m": m, "lambda": lam, "r": r, "T": T, "L": L,
            "delta": (m-1)/r, "mu_T": num.mu(T, eps, p)}


def tau_predicted_long(eps, p):
    """Paper I Cor. (first correction):
    (tau-T)/L = -log j + (m-1)/r * C + O(r^-2)."""
    q = long_params(eps, p)
    return q["T"] + q["L"]*(-np.log(J) + (q["m"]-1)/q["r"]*C_LONG)


def paper1_table(cases=((1.0, 0.05), (1.25, 0.05), (2.0, 0.01),
                        (2.0, 1e-4), (0.5, 0.05))):
    rows = []
    for p, eps in cases:
        q = long_params(eps, p)
        exact = st.t_sharp(eps, p)
        pred = tau_predicted_long(eps, p)
        rows.append({"p": p, "eps": eps, "r": q["r"], "T": q["T"],
                     "L": q["L"], "mu_T": q["mu_T"],
                     "tau_exact": exact, "tau_pred_long": pred,
                     "err_over_L": (exact-pred)/q["L"],
                     "err_r2_over_L": (exact-pred)/q["L"]*q["r"]**2,
                     "tau_pred_leander": st.t_sharp_predicted(eps, p)})
    return rows


def kt_audit_paper1():
    """Paper I numerical audit, (p,eps)=(1/2,0.05): bounded b(inf)=1,
    b(144700) ~ -0.006975913337, tau in (144892.90575,144892.90576).
    We check with backward integration (not their rational certificate)."""
    sol, zeros, _ = st.bounded_B(0.05, 0.5)
    return {"b_144700": float(sol.sol(144700.0)[0]),
            "tau": float(zeros[-1]),
            "b_claim": -0.006975913337,
            "tau_claim_lo": 144892.90575, "tau_claim_hi": 144892.90576}


# ---- Paper II: limiting last-zero density and reversal law ----

def last_zero_density(s):
    """rho(s)=2/(pi^2 (J0(e^-s)^2+Y0(e^-s)^2)), s>-log j01."""
    s = np.asarray(s, dtype=float)
    z = np.exp(-s)
    return np.where(s > -np.log(J),
                    2/(np.pi**2*(j0(z)**2 + y0(z)**2)), 0.0)


def last_zero_cdf(s):
    val, _ = quad(lambda u: float(last_zero_density(u)),
                  -np.log(J), s, epsabs=1e-12, limit=200)
    return val


def reversal_eps_probability(E, a=1.0):
    """Paper II: p0=1,p1=1/2, uniform-eps sampling on [E,2E],
    Pr(t_{p0}>a t_{p1}) ~ 3E/(32 a log^2(2/E))."""
    return 3*E/(32*a*np.log(2/E)**2)


def locked_example(Z0=10.0):
    """Paper II locked example (power laws, kappa=1/2): with
    Z1=Z0^2/pi every reference resonance is a follower resonance;
    with Z1=Z0^2/2 it is not. Algebra check of the resonance
    locations: reference resonances Z0=n*pi (phase), follower
    phase Z1/Z0 = Z0/pi resp. Z0/2."""
    return {"Z0": Z0, "Z1_locked": Z0**2/np.pi,
            "follower_phase_locked_over_pi": (Z0**2/np.pi)/Z0/np.pi,
            "Z1_unlocked": Z0**2/2,
            "follower_phase_unlocked_over_pi": (Z0**2/2)/Z0/np.pi}


# ---- Paper III: systems (diagonal checks) ----

def first_moment(eps, p):
    """int_0^inf t exp(-eps t^p) dt = Gamma(2/p)/(p eps^(2/p))."""
    return gamma(2/p)/(p*eps**(2/p))


def diagonal_system_check(eps=0.05, p=1.0):
    """K=k(t) I_2: B(t)=b(t) I, det B zero of multiplicity 2 at
    t_sharp; singular values of B'(tau)|ker are both |b'(tau)|.
    Paper III return-multiplicity statement in this diagonal case."""
    sol, zeros, _ = st.bounded_B(eps, p)
    tau = float(zeros[-1])
    bp = float(sol.sol(tau)[1])
    return {"tau": tau, "b_tau": float(sol.sol(tau)[0]),
            "singular_values": [abs(bp), abs(bp)],
            "first_moment": first_moment(eps, p)}


# ---- Paper IV: coupled / rotating example ----

def rotating_example():
    """M_c=diag(1,4), J=[[0,-1],[1,0]]: 2M_c-[J,M_c] has diagonal
    2,8 and determinant 7 (stiffness strictly decreasing)."""
    Mc = np.diag([1.0, 4.0])
    Jm = np.array([[0.0, -1.0], [1.0, 0.0]])
    A = 2*Mc - (Jm@Mc - Mc@Jm)
    return {"matrix": A, "diag": np.diag(A).tolist(),
            "det": float(np.linalg.det(A)),
            "eig_min": float(np.linalg.eigvalsh(A)[0])}


def constant_matrix_connection(b=2.0):
    """Paper IV constant M, eigenvalue b^2, d=0: bounded column
    J0(b e^-v); connection row sqrt(2/pi) e^{i(b-pi/4)}.
    Check J0 column ODE residual numerically at sample points and
    the large-z phase of the complex amplitude."""
    vs = np.linspace(-3, 3, 13)
    z = b*np.exp(-vs)
    # X=J0(z), X_ss+e^{-2v} b^2 X with s=v: z-derivatives via chain rule
    X = j0(z)
    Xs = z*j1(z)                      # d/dv J0(b e^-v)= z J1(z)
    Xss = -z**2*j0(z)  # -z d/dz(z J1(z)), J1'=J0-J1/z
    resid = Xss + np.exp(-2*vs)*b**2*X
    return {"b": b, "max_resid": float(np.max(np.abs(resid))),
            "phase": b - np.pi/4,
            "amplitude": float(np.sqrt(2/np.pi))}
