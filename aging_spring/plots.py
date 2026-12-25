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
                       t_wkb_breakdown, total_phase, remaining_phase)

plt.rcParams.update({"font.size": 11, "axes.spines.top": False,
                     "axes.spines.right": False, "figure.dpi": 150})


def fig_solutions(eps=0.05):
    fig, axes = plt.subplots(1, 3, figsize=(13, 3.8), sharey=False)
    for ax, p in zip(axes, (0.5, 1.0, 2.0)):
        sol = integrate(eps, p)
        t = np.linspace(0, sol.t[-1], 6000)
        ax.plot(t, sol.sol(t)[0], lw=1.2, label="x(t), x(0)=1, x'(0)=0")
        for tt, lab, col in [(t_stiffness(eps, p), "t: eps t^p=1", "tab:orange"),
                             (t_wkb_breakdown(eps, p), "t: mu=1 (WKB fails)", "tab:red")]:
            ax.axvline(tt, color=col, ls="--", lw=1.2, label=lab)
        ax.set_title(f"p = {p:g}")
        ax.set_xlim(0, 1.35*t_wkb_breakdown(eps, p))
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
        ax.plot(epss, [t_wkb_breakdown(e, p) for e in epss], color=col, lw=2,
                label=f"WKB breakdown mu=1, p={p:g}")
        ax.plot(epss, epss**(-1/(p+1)), color=col, ls="--", lw=1,
                label=f"naive perturbation fails eps^(-1/(p+1)), p={p:g}")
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
                  "mu ~ 1/(2 x remaining phase)")
    ax1.grid(alpha=.3)
    fig.tight_layout()
    return fig
