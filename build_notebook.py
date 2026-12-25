"""Build notebooks/aging_spring.ipynb (iceberg method: logic in aging_spring/)."""
import nbformat as nbf

nb = nbf.v4.new_notebook(metadata={"kernelspec": {"display_name": "Python 3",
                                                  "language": "python", "name": "python3"}})
md, code = nbf.v4.new_markdown_cell, nbf.v4.new_code_cell
cells = [
md(r"""# The aging spring: renormalisation, time scales, and freeze-out

**Problem** (Strogatz's challenge, generalising Cheng–Wu 1970; cf. Krisner–Troy 2026):

$$x'' + e^{-\varepsilon t^p}\,x = 0,\qquad t\ge 0,\ \varepsilon>0,\ p>0,$$

a mass on a spring whose stiffness $k(t)=e^{-\varepsilon t^p}$ decays ("ages").
$p=1$ is the classic model; $p>1$ accelerated, $p<1$ decelerated degradation.

**Headline results**

1. **Finite phase budget.** With $\omega(t)=e^{-\varepsilon t^p/2}$, the total phase
   $\Phi(\infty)=\int_0^\infty\omega\,dt=\Gamma(1+1/p)\,(2/\varepsilon)^{1/p}$ is *finite* for every
   $p>0$. There are only finitely many oscillations, ever ($\approx\Phi(\infty)/\pi$ zeros).
2. **Naive perturbation fails early**, at $t\sim\varepsilon^{-1/(p+1)}$, due to a secular term
   $\varepsilon\, t^{p+1}\sin t/(2(p+1))$. Goldenfeld renormalisation absorbs it into running
   amplitude/phase and resums to the WKB solution
   $x\approx A_0\,\omega^{-1/2}\cos(\Phi(t)+\phi_0)$, $A\propto e^{\varepsilon t^p/4}$.
3. **Freeze-out / transition** when the WKB parameter $\mu=|\omega'|/\omega^2$ reaches $O(1)$,
   equivalently when only $O(1)$ radian of phase remains:
   $\tfrac{\varepsilon p}{2}t_*^{p-1}e^{\varepsilon t_*^p/2}\approx1$, i.e.
   $t_*\approx\big(\tfrac{2}{\varepsilon}\log\tfrac1\varepsilon\big)^{1/p}$ to leading log order —
   much later than the stiffness time $\varepsilon^{-1/p}$.
4. **After freeze-out** $x(t)\sim a+bt$ (free particle). Generic solutions escape linearly;
   a codimension-one set is bounded ($b=0$, $x\to a$). For $p=1$ exactly:
   $x=AJ_0(z)+BY_0(z)$, $z=\tfrac2\varepsilon e^{-\varepsilon t/2}$, slope $=-B\varepsilon/\pi$,
   bounded iff $B=0$.

All symbolic steps are SymPy-checked and all scaling claims numerically validated below.
Code lives in the `aging_spring/` package (iceberg method); this notebook calls it."""),
code("""import sys, os
sys.path.insert(0, os.path.abspath('..'))
import numpy as np, pandas as pd
import sympy as sp
from aging_spring import symbolic_checks as sym
from aging_spring import numerics as num
from aging_spring import plots
pd.set_option('display.width', 140)"""),
md(r"""## 1. Naive perturbation and its secular breakdown

Expand $x=x_0+\varepsilon x_1+\cdots$ with $x(0)=1,\ x'(0)=0$: $x_0=\cos t$ and
$x_1''+x_1=t^p\cos t$. SymPy solves the concrete cases $p=1,2$ exactly:"""),
code("""for pv in (1, 2):
    r = sym.naive_expansion(pv)
    print(f"p={pv}:  x1 = {r['x1']}    ODE check: {r['check']}")"""),
md(r"""For general $p$, variation of parameters gives the resonant (secular) part
$\tfrac12\sin t\int_0^t s^p\,ds = t^{p+1}\sin t/(2(p+1))$:"""),
code("""r = sym.secular_growth()
print('secular term:', r['secular_term'])
print('naive expansion breaks when eps*t^(p+1) ~ 1, i.e. t ~', r['breakdown_time'])"""),
md(r"""So naive perturbation dies at $t\sim\varepsilon^{-1/(p+1)}$ — long before the stiffness
itself has decayed ($t\sim\varepsilon^{-1/p}$). The secular term is not a pathology; it is the
shadow of slowly drifting amplitude and phase. Renormalisation makes that drift explicit."""),
md(r"""## 2. Goldenfeld renormalisation $\to$ WKB

Write the naive solution with bare amplitude $A$ and phase $\phi$, re-expand about an arbitrary
renormalisation point $\tau$, and absorb the secular piece into renormalised $A(\tau),\phi(\tau)$.
Demanding $\tau$-independence (the RG condition) gives flow equations
$\dot A/A=\varepsilon p t^{p-1}/4$ and $\dot\Phi=\omega(t)+O(\varepsilon^2)$-consistent phase drift,
whose integral is exactly the WKB/adiabatic solution. SymPy verifies the flows and that the
$O(\varepsilon)$ expansion reproduces the secular term:"""),
code("""r = sym.rg_equations()
for k, v in r.items(): print(k, '=', v)"""),
md(r"""**Adiabatic regime** ($\mu\ll1$): $\;x(t)\approx A_0 e^{\varepsilon t^p/4}
\cos\!\big(\Phi(t)+\phi_0\big)$, $\Phi(t)=\int_0^t e^{-\varepsilon s^p/2}ds$.
Amplitude *grows* as the spring weakens (adiabatic invariant $E/\omega$), period stretches.
The WKB residual, relative to $\omega^2x$, is controlled by $\mu=|\omega'|/\omega^2$:"""),
code("""r = sym.wkb_ansatz_residual()
print('omega =', r['omega']); print('mu =', r['mu'])
print('relative residual (per unit x) =', r['relative_residual'])
print('WKB envelope max rel. error, mu<0.1, eps=0.05,p=1:', num.wkb_envelope_error(0.05, 1.0))
print('WKB envelope max rel. error, mu<0.1, eps=0.01,p=2:', num.wkb_envelope_error(0.01, 2.0))"""),
md(r"""## 3. The phase budget: why oscillation must stop

$\Phi(\infty)$ is finite for all $p>0$ (SymPy):"""),
code("""print('Phi(inf) =', sym.total_phase()['Phi_inf'], '  [= Gamma(1/p)/p * (2/eps)^(1/p)]')
plots.show(plots.fig_phase_budget(0.05, 1.0))"""),
md(r"""Remaining phase $\Phi(\infty)-\Phi(t)\approx \omega(t)/(\tfrac{\varepsilon p}{2}t^{p-1})$
(Laplace asymptotics), so $\mu\approx 1/(2\times\text{remaining phase})$: WKB breakdown and
"less than a radian left" are the same event. For $p=1$ this is exact:
$\mu\cdot(\Phi(\infty)-\Phi(t))\equiv1$."""),
md(r"""## 4. Time scales

| scale | meaning | size |
|---|---|---|
| $2\pi/\omega(t)$ | instantaneous period | grows as $e^{\varepsilon t^p/2}$ |
| $\varepsilon^{-1/(p+1)}$ | naive perturbation fails (secular) | earliest |
| $\varepsilon^{-1/p}$ | stiffness decayed to $e^{-1}$ | $\omega=e^{-1/2}$, still adiabatic |
| $t_*:\ \mu(t_*)=1$ | **freeze-out / WKB breakdown** | $\approx\big(\tfrac2\varepsilon\log\tfrac1\varepsilon\big)^{1/p}$ |
| $\gg t_*$ | free-particle drift $x\sim a+bt$ | slope set at freeze-out |

Note $t_*$ exceeds the stiffness time by the log factor: the spring is already feeble long
before the mass stops oscillating, because amplitude growth compensates."""),
code("""plots.show(plots.fig_timescales())"""),
code("""plots.show(plots.fig_solutions(0.05))"""),
md(r"""## 5. Regimes in $p$

- **$p<1$ (decelerated ageing):** stiffness decays sub-exponentially; phase budget
  $\Phi(\infty)\propto\varepsilon^{-1/p}$ is enormous, freeze-out extremely late
  ($t_*$ doubly sensitive to $\varepsilon$). Adiabatic regime dominates any practical horizon.
- **$p=1$ (classic):** exact Bessel solution (below); $t_*$ solves
  $\tfrac\varepsilon2 e^{\varepsilon t_*/2}=1$, i.e. $t_*=\tfrac2\varepsilon\log\tfrac2\varepsilon$.
- **$p>1$ (accelerated):** stiffness collapses comparatively abruptly; few oscillations
  unless $\varepsilon$ is tiny; transition layer relatively sharp, WKB window narrow.

In all cases the *sequence* is the same: adiabatic oscillation $\to$ freeze-out layer
($\mu\sim1$, remaining phase $\sim1$) $\to$ linear drift. Only the clock changes."""),
md(r"""## 6. Exact benchmark: $p=1$ Bessel solution"""),
code("""r = sym.bessel_p1()
print('z =', r['z']); print('solution =', r['solution'])
print('residual zero:', r['residual_is_zero'])
print('late time:', r['late_time'], ' slope:', r['asymptotic_slope'], ' bounded iff:', r['bounded_iff'])"""),
md(r"""As $t\to\infty$, $z\to0$: $J_0(z)\to1$ (bounded part), $Y_0(z)\sim\tfrac2\pi\ln z$ gives the
linear drift. Zeros are finite because $J_0,Y_0$ have finitely many zeros in $z\in(0,2/\varepsilon]$."""),
md(r"""## 7. Numerical validation

Zero counts vs phase budget $\Phi(\infty)/\pi$; last zero vs freeze-out predictions
$t_{\mu=1}$ and $t_{\text{phase}=1}$; asymptotic slope (IC $x(0)=1,x'(0)=0$):"""),
code("""df = pd.DataFrame(num.sweep())
df.round(3)"""),
md(r"""Reading the table: $n_{\text{zeros}}\approx\Phi(\infty)/\pi$ up to an $O(1)$ phase offset
(initial phase matters, as it must); the last zero sits near $t_{\mu=1}\approx t_{\text{phase}=1}$,
confirming freeze-out scaling; slopes are small because amplitude growth and frequency decay
nearly cancel in $x'\sim A\omega$ at freeze-out ($A_*\omega_*\sim\sqrt{\varepsilon}$-ish for $p=1$).
This is consistent with Krisner–Troy's threshold $t^*(\varepsilon,p)$: a zero after $t^*$ forces
eventual monotonic escape — our $t_*$ is the scaling estimate of that threshold."""),
md(r"""## 8. Bounded vs escaping solutions

Asymptotic slope $b$ is a linear functional of the initial conditions, so $\{b=0\}$ is a line
through the origin in IC space: bounded solutions exist but are codimension-one (non-generic).
Numerically, for $\varepsilon=0.05,\ p=1$, the bounded combination $x_1+b\,x_2$:"""),
code("""print(num.bounded_solution(0.05, 1.0))
print(num.bounded_solution(0.05, 2.0))"""),
md(r"""## 9. Summary and honest limitations

- Renormalisation resums the secular term into WKB amplitude/phase; validity $\mu\ll1$,
  envelope error $\lesssim10^{-3}$ in the adiabatic window tested.
- Freeze-out at $\mu\sim1$ $\Leftrightarrow$ remaining phase $\sim1$ rad;
  $t_*\approx\big(\tfrac2\varepsilon\log\tfrac1\varepsilon\big)^{1/p}$ (leading-log; use
  $\mu(t_*)=1$ for quantitative work, as in the table).
- Post-freeze-out: $x\sim a+bt$; bounded iff $b=0$ (codimension one; $B=0$ for $p=1$).
- **Limitations:** leading-order RG/WKB only (no uniform approximation through the
  freeze-out layer — that needs a matched inner solution, the natural next step);
  $O(1)$ constants in $t_*$ and zero counts depend on initial phase; $p<1$ numerics are
  expensive because $\Phi(\infty)$ explodes as $\varepsilon^{-1/p}$; nothing here reproves
  Krisner–Troy's rigorous threshold — it identifies its scaling origin.

*References: Cheng & Wu, Stud. Appl. Math. 49 (1970); Goldenfeld, Lectures on Phase
Transitions and the Renormalization Group (1992); Krisner & Troy, Discrete Contin. Dyn.
Syst. 46 (2026) 331–347; Strogatz, Asymptotics & Perturbation Methods lectures (Cornell).*"""),
]
nb.cells = cells
nbf.write(nb, "notebooks/aging_spring.ipynb")
print("written", len(cells), "cells")
