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
3. **Freeze-out / transition.** Two nearby but distinct scales must not be conflated:
   the Krisner–Troy threshold $t_*$ defined by
   $\int_{t_*}^\infty e^{-\varepsilon\eta^p}(\eta-t_*)\,d\eta=1$ (a zero after $t_*$ forces
   monotonic escape), and $t_{\mu=1}$ where the WKB parameter $\mu=|\omega'|/\omega^2$ reaches 1.
   Laplace asymptotics give $\int_t^\infty e^{-\varepsilon\eta^p}(\eta-t)d\eta\sim1/(4\mu(t)^2)$,
   so $t_*$ sits at $\mu\approx1/2$ (exactly $1/2$ for $p=1$) and precedes $t_{\mu=1}$;
   $\mu=1$ corresponds to $\approx1$ radian of phase remaining (exactly, for $p=1$; $t_*$ has $\approx2$).
   Leading-log only: $t_*\sim\big(\tfrac{2}{p\varepsilon}\log\tfrac1\varepsilon\big)^{1/p}$ as
   $\varepsilon\to0$ — not quantitative at moderate $\varepsilon$ (log-log terms are large,
   especially for $p<1$); the table uses the exact integral condition.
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
md(r"""For general $p$, variation of parameters gives the leading resonant (secular) part
$\tfrac12\sin t\int_0^t s^p\,ds = t^{p+1}\sin t/(2(p+1))$. Note it does not solve the $x_1$
equation alone: its residual is $(p/2)t^{p-1}\sin t$, lower order by $t^{-2}$ — that is the
precise sense of "leading resonant part":"""),
code("""r = sym.secular_growth()
print('secular term:', r['secular_term'])
print('residual of secular term alone:', r['residual_of_secular_alone'],
      ' lower order:', r['residual_is_lower_order'])
print('naive expansion breaks when eps*t^(p+1) ~ 1, i.e. t ~', r['breakdown_time'])"""),
md(r"""So naive perturbation dies at $t\sim\varepsilon^{-1/(p+1)}$ — long before the stiffness
itself has decayed ($t\sim\varepsilon^{-1/p}$). The secular term is not a pathology; it is the
shadow of slowly drifting amplitude and phase. Renormalisation makes that drift explicit."""),
md(r"""## 2. Goldenfeld renormalisation $\to$ WKB

Write the naive solution with bare amplitude $A$ and phase $\phi$ (amplitude piece
$\varepsilon t^p\cos\theta/4$ plus secular piece), re-expand $t^p,t^{p+1}$ about an arbitrary
renormalisation point $\tau$, and absorb the $\tau$-only pieces into renormalised
$A(\tau)=A[1+\varepsilon\tau^p/4]$, $\phi(\tau)=\phi-\varepsilon\tau^{p+1}/(2(p+1))$,
leaving a remainder $\propto(t-\tau)$. Demanding $\tau$-independence (the RG condition
$dx/d\tau=0$ at $t=\tau$) gives flow equations $\dot A/A=\varepsilon p\tau^{p-1}/4$ and
$\dot\phi=-\varepsilon\tau^p/2$. Integrating, the amplitude resums *exactly* to the WKB factor
$e^{\varepsilon t^p/4}$, while the phase is the $O(\varepsilon)$ truncation of $\Phi(t)-t$
($\Phi'=\omega$ resums all orders). SymPy verifies the absorption identity as an exact
polynomial identity and integrates the flows:"""),
code("""r = sym.rg_derivation()
for k, v in r.items(): print(k, '=', v)
print()
print('WKB O(eps) expansion vs exact x1 (amplitude + secular pieces):')
for k, v in sym.wkb_first_order_check().items(): print(k, '=', v)"""),
md(r"""**Adiabatic regime** ($\mu\ll1$): $\;x(t)\approx A_0 e^{\varepsilon t^p/4}
\cos\!\big(\Phi(t)+\phi_0\big)$, $\Phi(t)=\int_0^t e^{-\varepsilon s^p/2}ds$.
Amplitude *grows* as the spring weakens (adiabatic invariant $E/\omega$), period stretches.
The WKB residual, relative to $\omega^2x$, is controlled by $\mu=|\omega'|/\omega^2$:"""),
code("""r = sym.wkb_ansatz_residual()
print('omega =', r['omega']); print('mu =', r['mu'])
print('Q =', r['Q'], ' residual/x = -Q:', r['residual_per_x_equals_minus_Q'])
print('dimensionless residual (x\'\'+omega^2 x)/(omega^2 x) = -Q/omega^2 =',
      r['dimensionless_residual'])
print('WKB envelope max rel. error, mu<0.1, eps=0.05,p=1:', num.wkb_envelope_error(0.05, 1.0))
print('WKB envelope max rel. error, mu<0.1, eps=0.01,p=2:', num.wkb_envelope_error(0.01, 2.0))"""),
md(r"""## 3. The phase budget: why oscillation must stop

$\Phi(\infty)$ is finite for all $p>0$ (SymPy):"""),
code("""print('Phi(inf) =', sym.total_phase()['Phi_inf'], '  [= Gamma(1/p)/p * (2/eps)^(1/p)]')
plots.show(plots.fig_phase_budget(0.05, 1.0))"""),
md(r"""Remaining phase $\Phi(\infty)-\Phi(t)\approx \omega(t)/(\tfrac{\varepsilon p}{2}t^{p-1})$
(Laplace asymptotics), so $\mu\approx 1/(\text{remaining phase})$: $\mu=1$ is
"one radian left", and the Krisner–Troy $t_*$ ($\mu\approx1/2$) is "two radians left".
For $p=1$, $\mu\cdot(\Phi(\infty)-\Phi(t))\equiv1$ exactly."""),
md(r"""## 4. Time scales

| scale | meaning | size |
|---|---|---|
| $2\pi/\omega(t)$ | instantaneous period | grows as $e^{\varepsilon t^p/2}$ |
| $\varepsilon^{-1/(p+1)}$ | naive perturbation fails (secular) | earliest |
| $\varepsilon^{-1/p}$ | stiffness decayed to $e^{-1}$ | $\omega=e^{-1/2}$, still adiabatic |
| $t_*$: Krisner–Troy integral $=1$ | **freeze-out threshold** ($\mu\approx1/2$, $\sim$2 rad left) | $\sim\big(\tfrac{2}{p\varepsilon}\log\tfrac1\varepsilon\big)^{1/p}$ leading-log only |
| $t_{\mu=1}:\ \mu=1$ | WKB adiabaticity lost ($\approx1$ rad left) | later than $t_*$ |
| $\gg t_{\mu=1}$ | free-particle drift $x\sim a+bt$ | slope set at freeze-out |

For small $\varepsilon$ and moderate $p$, $t_*$ exceeds the stiffness time by the log factor:
the spring is feeble long before oscillation stops, because amplitude growth compensates.
This is not uniform in $p$: for large $p$ the factor $(\log(1/\varepsilon)/p)^{1/p}\to1$ and
freeze-out follows stiffness collapse closely."""),
code("""plots.show(plots.fig_timescales())"""),
code("""plots.show(plots.fig_solutions(0.05))"""),
md(r"""## 5. Regimes in $p$

- **$p<1$ (decelerated ageing):** stiffness decays sub-exponentially; phase budget
  $\Phi(\infty)\propto\varepsilon^{-1/p}$ is enormous, freeze-out extremely late
  ($t_*$ doubly sensitive to $\varepsilon$). Adiabatic regime dominates any practical horizon.
- **$p=1$ (classic):** exact Bessel solution (below); $t_*=\tfrac2\varepsilon\log\tfrac1\varepsilon$
  exactly ($\mu(t_*)=1/2$), while $t_{\mu=1}=\tfrac2\varepsilon\log\tfrac2\varepsilon$.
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

Zero counts vs phase budget $\Phi(\infty)/\pi$; last zero vs both freeze-out scales
$t_*$ (exact Krisner–Troy integral, closed form via incomplete gammas) and $t_{\mu=1}$;
asymptotic slope (IC $x(0)=1,x'(0)=0$):"""),
code("""df = pd.DataFrame(num.sweep())
df.round(3)"""),
md(r"""Reading the table: $n_{\text{zeros}}\approx\Phi(\infty)/\pi$ up to an $O(1)$ phase offset
(initial phase matters, as it must); the last zero is compared against both $t_*$ and
$t_{\mu=1}$ (ratios in the last columns) — it need not exceed $t_*$ for these ICs, since
Krisner–Troy only forces escape *if* a zero occurs after $t_*$; slopes are small because
amplitude growth and frequency decay nearly cancel in $x'\sim A\omega$ at freeze-out."""),
md(r"""## 8. Bounded vs escaping solutions

Asymptotic slope $b$ is a linear functional of the initial conditions, so $\{b=0\}$ is a line
through the origin in IC space: bounded solutions exist but are codimension-one (non-generic).
Numerically, for $\varepsilon=0.05,\ p=1$, the bounded combination $x_1+b\,x_2$:"""),
code("""print(num.bounded_solution(0.05, 1.0))
print(num.bounded_solution(0.05, 2.0))"""),
md(r"""## 9. Summary and honest limitations

- Renormalisation resums the secular term into WKB amplitude/phase; validity $\mu\ll1$,
  envelope error $\lesssim10^{-3}$ in the adiabatic window tested.
- Freeze-out: Krisner–Troy $t_*$ (integral condition, $\mu\approx1/2$, $\sim2$ rad left)
  precedes $t_{\mu=1}$ ($\mu=1$, $\sim1$ rad left);
  $t_*\sim\big(\tfrac{2}{p\varepsilon}\log\tfrac1\varepsilon\big)^{1/p}$ is leading-log only —
  use the exact integral condition for quantitative work, as in the table.
- Post-freeze-out: $x\sim a+bt$; bounded iff $b=0$ (codimension one; $B=0$ for $p=1$).
- **Limitations:** leading-order RG/WKB only (no uniform approximation through the
  freeze-out layer — that needs a matched inner solution, the natural next step);
  $O(1)$ constants in zero counts depend on initial phase;
  **for $p<1$, $\mu(t)\to\infty$ as $t\to0$**: WKB is invalid in an initial non-adiabatic
  layer and only becomes valid after $\mu$ dips below 1; the phase integral is then a
  late-time phase budget, not a uniform approximation from $t=0$ (amplitude/phase matching
  across the initial layer is not done here); $p<1$ numerics are
  expensive because $\Phi(\infty)$ explodes as $\varepsilon^{-1/p}$; nothing here reproves
  Krisner–Troy's rigorous threshold — it identifies its scaling origin.

*References: Cheng & Wu, Stud. Appl. Math. 49 (1970); Goldenfeld, Lectures on Phase
Transitions and the Renormalization Group (1992); Krisner & Troy, Discrete Contin. Dyn.
Syst. 46 (2026) 331–347; Strogatz, Asymptotics & Perturbation Methods lectures (Cornell).*"""),
]
nb.cells = cells
nbf.write(nb, "notebooks/aging_spring.ipynb")
print("written", len(cells), "cells")
