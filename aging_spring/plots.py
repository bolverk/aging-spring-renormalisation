"""Figures for the notebook. Labels legible, encodings legended."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import io
from IPython.display import Image, display

def show(fig):
    buf = io.BytesIO()
    fig.savefig(buf, format="png", bbox_inches="tight")
    plt.close(fig)
    display(Image(data=buf.getvalue()))

from .numerics import (integrate, omega, mu, t_stiffness,
                       t_mu1, t_star, t_naive, total_phase, remaining_phase)

plt.rcParams.update({"font.size": 11, "axes.spines.top": False,
                     "axes.spines.right": False, "figure.dpi": 150})


def fig_solutions(eps=0.05):
    fig, axes = plt.subplots(1, 3, figsize=(13, 3.8), sharey=False)
    for ax, p in zip(axes, (0.5, 1.0, 2.0)):
        sol = integrate(eps, p)
        t = np.linspace(0, sol.t[-1], 6000)
        ax.plot(t, sol.sol(t)[0], lw=1.2, label="x(t), x(0)=1, x'(0)=0")
        for tt, lab, col in [(t_stiffness(eps, p), "t: eps t^p=1", "tab:orange"),
                             (t_star(eps, p), "t_star (Krisner-Troy)", "tab:purple"),
                             (t_mu1(eps, p), "t: mu=1 (WKB fails)", "tab:red")]:
            ax.axvline(tt, color=col, ls="--", lw=1.2, label=lab)
        ax.set_title(f"p = {p:g}")
        ax.set_xlim(0, 1.35*t_mu1(eps, p))
        vis = sol.sol(t[t <= 1.35*t_mu1(eps, p)])[0]
        pad = 0.08*(vis.max()-vis.min()+1e-9)
        ax.set_ylim(vis.min()-pad, vis.max()+pad)
        ax.set_xlabel("t", fontsize=13)
        ax.grid(alpha=.3)
        ax.legend(fontsize=8, frameon=False, loc="upper left")
    axes[0].set_ylabel("x(t)", fontsize=13)
    fig.suptitle(f"Aging spring, eps = {eps}: oscillation, freeze-out, linear escape")
    fig.tight_layout()
    return fig


def fig_timescales():
    epss = np.logspace(-4, -1.3, 60)
    fig, ax = plt.subplots(figsize=(8.5, 5.2))
    for p, col in [(0.5, "tab:blue"), (1.0, "tab:orange"), (2.0, "tab:green")]:
        ax.plot(epss, [t_stiffness(e, p) for e in epss], color=col, ls=":",
                label=f"stiffness time eps^(-1/p), p={p:g}")
        ax.plot(epss, [t_star(e, p) for e in epss], color=col, lw=2,
                label=f"t_star Krisner-Troy, p={p:g}")
        ax.plot(epss, [t_mu1(e, p) for e in epss], color=col, ls="-.", lw=1.2,
                label=f"mu=1 WKB breakdown, p={p:g}")
        ax.plot(epss, [t_naive(e, p) for e in epss], color=col, ls="--", lw=1,
                label=f"naive fails eps^(-1/(p+1)), p={p:g}")
    ax.set_xscale("log"); ax.set_yscale("log")
    ax.set_xlabel("epsilon", fontsize=14)
    ax.set_ylabel("time scale", fontsize=14)
    ax.set_title("Time scales vs epsilon (colour = p, line style = scale)")
    ax.grid(alpha=.3, which="both")
    ax.legend(fontsize=8, frameon=False, ncol=2)
    fig.tight_layout()
    return fig


def fig_phase_budget(eps=0.05, p=1.0):
    sol = integrate(eps, p)
    t = np.linspace(0.01, sol.t[-1], 2000)
    fig, ax1 = plt.subplots(figsize=(8.5, 4.6))
    ax1.plot(t, [remaining_phase(tt, eps, p) for tt in t],
             color="tab:purple", lw=2, label="remaining phase Phi(inf)-Phi(t) [rad]")
    ax1.axhline(1, color="tab:purple", ls=":", lw=1)
    ax1.set_xlabel("t", fontsize=14)
    ax1.set_ylabel("remaining phase (rad)", fontsize=13, color="tab:purple")
    ax1.tick_params(axis="y", labelcolor="tab:purple")
    ax2 = ax1.twinx()
    ax2.plot(t, mu(t, eps, p), color="tab:red", lw=2, label="mu = |omega'|/omega^2")
    ax2.axhline(1, color="tab:red", ls=":", lw=1)
    ax2.set_ylabel("mu (WKB small parameter)", fontsize=13, color="tab:red")
    ax2.tick_params(axis="y", labelcolor="tab:red")
    ax2.set_yscale("log")
    ax1.set_title(f"Freeze-out is a phase-budget statement (eps={eps}, p={p:g}):\n"
                  "mu ~ 1/(remaining phase)")
    ax1.grid(alpha=.3)
    fig.tight_layout()
    return fig


def fig_sharp_layer(eps=0.05, p=1.25):
    """Bounded solution B in layer variable vs Leander's Bessel
    approximation; sharp vs Krisner-Troy threshold marked."""
    from . import sharp_threshold as st
    prof = st.layer_profile(eps, p)
    bal = prof["bal"]
    fig, ax = plt.subplots(figsize=(8.5, 4.8))
    ax.plot(prof["z"], prof["B"], lw=2, label="B (numerical, B(inf)=1)")
    ax.plot(prof["z"], prof["approx"], ls="--", lw=1.6,
            label="J0(s) + sigma b(z)  (Leander layer approx.)")
    ax.plot(prof["z"], prof["J0"], ls=":", lw=1.4, label="J0(s) alone")
    ax.axhline(0, color="k", lw=0.8)
    z_sharp = (st.t_sharp(eps, p) - bal["T"])/bal["Delta"]
    z_kt = (t_star(eps, p) - bal["T"])/bal["Delta"]
    ax.axvline(z_sharp, color="tab:red", ls="--", lw=1.4,
               label=f"t_sharp (last zero of B), z={z_sharp:.2f}")
    ax.axvline(z_kt, color="tab:purple", ls="-.", lw=1.4,
               label=f"t*_KT (Krisner-Troy, M=1), z={z_kt:.2f}")
    ax.axvline(st.Z0, color="grey", ls=":", lw=1.2,
               label=f"z0={st.Z0:.3f} (J0 last zero)")
    ax.set_xlabel("z = (t - T)/Delta  (layer variable)", fontsize=13)
    ax.set_ylabel("B", fontsize=13)
    ax.set_title(f"Bessel inner layer, eps={eps}, p={p:g} "
                 f"(U={bal['U']:.2f}, sigma={bal['sigma']:.3f})")
    ax.grid(alpha=.3)
    ax.legend(fontsize=9, frameon=False, loc="lower right")
    fig.tight_layout()
    return fig


def fig_error_scaling():
    """Sharp-threshold prediction error (layer units) vs U, p=1.5,2."""
    from . import sharp_threshold as st
    fig, ax = plt.subplots(figsize=(8.5, 4.8))
    for p, col in [(1.5, "tab:blue"), (2.0, "tab:green")]:
        rows = st.error_scaling(p, (1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 1e-5))
        U = [r["U"] for r in rows]
        err = [abs(r["err_over_Delta"]) for r in rows]
        ax.loglog(U, err, "o-", color=col, label=f"p={p:g}: |error|/Delta")
    U = np.array([3, 30.0])
    ax.loglog(U, 0.5*U**-2, "k--", lw=1.2, label="0.5 U^-2 (claimed order)")
    ax.set_xlabel("U = eps T^p", fontsize=13)
    ax.set_ylabel("|t_sharp - prediction| / Delta", fontsize=13)
    ax.set_title("Leander t_sharp formula: error vs U (claim O(U^-2))")
    ax.grid(alpha=.3, which="both")
    ax.legend(fontsize=9, frameon=False)
    fig.tight_layout()
    return fig
