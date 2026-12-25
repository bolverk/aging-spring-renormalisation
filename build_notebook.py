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
   the Krisner–Troy threshold $t_*^{\rm KT}$ defined by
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
from aging_spring import sharp_threshold as st
from aging_spring import remaining_phase as rp
from aging_spring import long_papers as lp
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

md(r"""## 9. Sharp threshold and Bessel inner layer (Leander, reproduced)

**Attribution.** This section reproduces and independently verifies results from
Corey Leander (GitHub `coreyman317`), *When does an aging spring stop oscillating?
Renormalization and the transition to free motion* (25 Dec 2026),
<https://github.com/coreyman317/aging-spring> — a response to the same Strogatz
challenge. That paper discloses multi-model AI authorship (Claude, GPT-6.3 Astra,
Gemini 4 Neon, prompted by the author) and no peer review; its repo contains only
the PDF and LaTeX source, with **no licence file**, so no text or code is copied
here: formulas are restated for verification and all code is ours
(`aging_spring/sharp_threshold.py`). Origination is Leander's; our contribution
is the SymPy/numerical check.

**Notation.** Leander's $t_*$ is *not* the Krisner–Troy $t_*^{\rm KT}$ of §4.
Write $t_{\rm sharp}$ for Leander's: the last zero of the bounded solution
$B$ normalised by $B(\infty)=1$ (Volterra equation
$B(t)=1-\int_t^\infty (r-t)k(r)B(r)\,dr$). Claim: no nonzero solution crosses
zero twice after $t_{\rm sharp}$, every unbounded solution crosses exactly once
after it, and $t_{\rm sharp}<t_*^{\rm KT}$, with
$(t_*^{\rm KT}-t_{\rm sharp})/\Delta\to|z_0|\approx0.369$ as $\varepsilon\to0$
(the "$\approx0.37\Delta$ later" statement). With balance time $T$
($h(T)=\omega(T)$, $h=\varepsilon p t^{p-1}$, i.e. $\mu(T)=1/2$),
$U=\varepsilon T^p$, $\Delta=1/\omega(T)$, $\sigma=(1-1/p)/U$, the layer
$z=(t-T)/\Delta$ is governed by $x_{zz}+e^{-z}x=0$ (solutions
$J_0(s),Y_0(s)$, $s=2e^{-z/2}$), first correction $b(z)$, and

$$t_{\rm sharp}=T+\Delta\big[z_0-c_*\sigma+O(U^{-2})\big],\qquad
v=-\sqrt{\tfrac{\kappa}{\pi}}\Big[(1+m\sigma)
\sin\big(\Phi_\infty-\tfrac\pi4+\tfrac{\pi\sigma}{2}+\vartheta\big)+O(U^{-2})\Big]$$

for unit data $(\cos\vartheta,-\sin\vartheta)$, where $j\approx2.4048$ is the
first zero of $J_0$, $z_0=-2\log(j/2)\approx-0.3687$, $m=1+\gamma$,
$c_*=(z_0^2+4z_0+8)/2-2/(j^2J_1(j)^2)\approx2.0475$. SymPy checks the layer
equation, $b(z)$'s inhomogeneous equation, the $K(z)$ expansion, the $c_*$
derivation and the snap energy identity:"""),
code("""print('j, z0, m, c* =', st.J, st.Z0, st.M_CONST, st.C_STAR)
for k, v in sym.leander_layer_checks().items(): print(k, '=', v)"""),
md(r"""Numerically, $B$ is constructed by backward integration from
$T+40\Delta$ with $B=1,B'=0$ (tail error exponentially small in the layer
variable); $v=B(0)\beta-B'(0)\alpha$ exactly (Wronskian). Reproducing
Leander's Table 1 (release from rest) in full — every column, theirs and ours:"""),
code("""df1 = pd.DataFrame(st.reproduce_table1())
df1[['p','eps','sigma','T','t_sharp','t_sharp_theirs','t_sharp_pred',
     'err_over_Delta','last_zero','last_theirs','N','N_theirs','v','v_theirs',
     'v_pred','t_star_kt','kt_gap_over_Delta']].round(4)"""),
md(r"""All eight rows reproduce to the printed digits ($\sigma,T,t_{\rm sharp}$,
prediction, last zero, $N$, $v$, $v$ predicted). The prediction error in layer
units is small when $U$ is large and $O(1)$ in the last two rows ($U=2.36,1.70$),
as Leander states (slow convergence). The KT gap
$(t_*^{\rm KT}-t_{\rm sharp})/\Delta$ runs $0.24$–$0.42$ in the table,
tending to $|z_0|=0.369$ (exact at $p=1$, where $\sigma=0$ and the
$t_{\rm sharp}$ formula is exact). Error scaling in $U$:"""),
code("""plots.show(plots.fig_sharp_layer(0.05, 1.25))
plots.show(plots.fig_error_scaling())
print(pd.DataFrame(st.error_scaling(2.0)).round(5).to_string(index=False))"""),
md(r"""**Ordering reversal.** Smaller $p$ eventually gives more zeros and a later
$t_{\rm sharp}$, yet the *last crossing* order can reverse: at
$\varepsilon=0.05532086$ vs $0.05532088$ (release from rest, both springs),
Leander's example has $p=1.25$ last zero jumping $8.18\times10^6\to25.83$
while $p=0.5$ stays $\approx1.21\times10^5$. Reproduced below (the huge
crossing is computed as $-\text{intercept}/v$ from the exact velocity and
late-time intercept, not by integrating to $10^7$):"""),
code("""print(pd.DataFrame(st.reversal_check()).to_string(index=False))"""),
md(r"""**Large-$p$ snap.** $V=\max|v|=\sqrt{B(0)^2+B'(0)^2}$ satisfies
$V^2=\mathbb{E}[B(\tau)^2]\le1$ for Weibull $\tau$ with survival function $k$,
and $V=1-\tfrac12\mathrm{Var}(\tau)+O((R/p)^4)$ when $R/p$ is small.
At $R=50$ (Leander's figure):"""),
code("""print(pd.DataFrame([st.snap_V(50, p) for p in (3,10,25,50,100,200,400)]).round(4).to_string(index=False))"""),
md(r"""$V\le1$ throughout and the snap approximation is accurate at $p=200,400$
($R/p$ small), as claimed; it is not applicable at small $p$ (where
$\mathrm{Var}(\tau)$ is huge and the formula is outside its regime).

**Verdict:** every quantitative claim checked — constants, Table 1, reversal
example, snap values, $O(U^{-2})$ error order — reproduces. We did not
re-derive the proofs (Volterra/matching arguments are Leander's); the
uniform inner approximation and connection coefficients that §9 of the
literature review listed as missing are supplied by that paper."""),


md(r"""## 10. Remaining-phase formulation (ChatGPT / Grok efforts, verified)

**Attribution.** Two further AI-assisted efforts on the same challenge —
a ChatGPT share (<https://chatgpt.com/s/cx_6b2df25898bc8191b29150092d6b3723>,
manuscript inaccessible to us; claims as extracted) and a Grok page by
Yev Marusenko
(<https://generalized-aging-spring-renormalization-hlpu.pages.grok.bot/>,
readable only as summary) — formulate freeze-out in the *remaining phase*
$z(t)=\int_t^\infty\omega\,ds$: centre $T$ by $z(T)=1$ (so $\mu(T)\approx1$),
$L=\varepsilon T^p/2$, width $\Delta_z=T/(pL)$, universal layer
$X_{ss}+e^{-2s}X=0$ in $s=(t-T)/\Delta_z$ (solution $J_0(e^{-s})$), and

$$t_{\rm sharp}=T-\Delta_z\ln j_{01}+O(\Delta_z/L),\qquad
v_\infty=-f'(0)\ \text{(Wronskian)},$$

with $j_{01}\approx2.4048$ the first zero of $J_0$. No text/code copied;
all code ours (`aging_spring/remaining_phase.py`). **Novel vs duplicate:**
the sharp threshold, Bessel layer, Wronskian velocity and Krisner–Troy
Fig. 3 correction ($v=+0.2267213140$ at $p=1.25,\varepsilon=0.05$, verified
in §9) duplicate Leander/ours. The clarifying contribution is the
$z$-coordinate centre $z(T)=1$ and the equivalent layer variable.
SymPy checks the layer solution and the exact $z$-coordinate ODE
$X_{zz}+\mu X_z+X=0$ (so $z$ is *not* an exact oscillator coordinate at
finite $\varepsilon$; $\mu$ is the obstruction):"""),
code("""for k, v in sym.remaining_phase_checks().items(): print(k, '=', v)"""),
md(r"""**The $0.184\Delta$ vs $0.37\Delta$ discrepancy is a $\Delta$ convention,
not a contradiction.** Leander's $\Delta_L=1/\omega(T_L)$ is evaluated at
the balance time ($\mu=1/2$); $\Delta_z$ at the $z=1$ centre ($\mu\approx1$,
later, where $\omega$ is asymptotically half as large), so
$\Delta_z/\Delta_L\to2$. Hence
$(t_*^{\rm KT}-t_{\rm sharp})/\Delta_z\to|z_0|/2=0.18433$ while
$/\Delta_L\to|z_0|=0.36866$ — both correct, exact at $p=1$ for every
$\varepsilon$. Table at $\varepsilon=0.05$ (zeros/$t_{\rm sharp}$/$v$ exact
via §9; prediction and both KT-gap units from the $z$ formulation):"""),
code("""dfz = pd.DataFrame(rp.table_eps005())
dfz.round(5)"""),
md(r"""Prediction error is $O(\Delta_z/L)$ with an $O(0.1$–$0.8)$ coefficient
(worst at $p=0.5$, where Leander's $\sigma$ correction, §9, is doing real
work; the $z$ formula has no $\sigma$ term). Error scaling at $p=2$:"""),
code("""print(pd.DataFrame(rp.error_scaling_z()).round(5).to_string(index=False))
print('Prufer exact count vs ceil(Phi_inf/pi):',
      rp.prufer_zero_count(0.2, 1.0), rp.prufer_zero_count(0.1, 1.25))"""),
md(r"""**Zero count.** An exact count exists via the Prüfer angle
$\theta'=\cos^2\theta+k\sin^2\theta$ (zeros at $\theta=m\pi$), but it is
tautological — integrating $\theta$ is equivalent to integrating $x$ — and
$N=\lceil\Phi_\infty/\pi\rceil$ is *not* exact at moderate $\varepsilon$
(counterexamples above: $N=3$, $\lceil\Phi_\infty/\pi\rceil=4$). It holds
in the $\varepsilon=0.05$ table and asymptotically. **Bounded-case
spacing:** successive $\varepsilon$ with $B(0)=0$ have
$\Delta z(0)=\Delta\Phi_\infty\to\pi$ as $\varepsilon\to0$, but not exactly
$\pi$ at finite $\varepsilon$ ($p=1$: $\Phi_\infty$ are $J_0$ zeros, spacing
$<\pi$; $p=1.25$: spacing $>\pi$, decreasing to $\pi$):"""),
code("""sp_ = rp.bounded_spacing(1.25, eps_lo=0.04, eps_hi=0.25, n_scan=30)
print(pd.DataFrame(sp_).round(6).to_string(index=False))"""),
md(r"""**Verdict:** remaining-phase centre/layer/prediction verified and
equivalent to Leander's formulation (cleaner centre, coarser error term —
no $\sigma$ correction); $0.18433\Delta_z\equiv0.36866\Delta_L$;
exact-zero-count and $\Delta z(0)=\pi$ claims hold only in the
Prüfer/asymptotic senses stated above."""),


md(r"""## 11. Long Papers I–IV (assimilated, verified where checkable)

**Attribution/provenance.** Christopher D. Long, aging-oscillators
series, Hexagon 2612.07724v1–07727v1 (25 Dec 2026), sources at
github.com/long-mathematics/aging-oscillators (no licence; no text/code
copied, all code ours in `aging_spring/long_papers.py`). Papers state
ChatGPT generated arguments/manuscript, AI-assisted checks, **no human
verification or refereeing**. We verify formulas/numerics, not proofs.

**Paper I** (varying-order Bessel connection): centre $\mu(T)=1$,
$L=\Delta_z$ (§10), model $B_*\propto\sqrt{1+\delta s}\,
J_\nu(z_*)$, $\nu=\delta/(2(1-\delta))$, SymPy residual zero;
first correction $(\tau-T)/L=-\log j_{01}+\frac{m-1}{r}\mathcal C
+O(r^{-2})$, $m=1/p$, $\mathcal C\simeq0.1867155315$ (integral and
closed forms agree to $10^{-13}$). This $\sigma$-type correction makes
the prediction sharper than §10 and comparable/better than Leander §9
at the cases below; error$\times r^2/L$ stays $O(0.01$–$0.05)$,
consistent with $O(r^{-2})$. KT audit $(p,\varepsilon)=(1/2,0.05)$:
$\tau=144892.905757$ in their bracket, $b(144700)$ matches to
$6\times10^{-11}$ (our backward integration, not their rational
certificate). Novel vs duplicate: sharp threshold/counting/escape
duplicate Leander/§10 in content; varying-order connection matrix,
general aging laws, transcendence consequences are beyond them
(proofs unverified; transcendence rests on Siegel-type results)."""),
code("""print('C closed/integral:', lp.C_LONG, lp.c_long_integral())
print(pd.DataFrame(lp.paper1_table()).round(6).to_string(index=False))
print(lp.kt_audit_paper1())
print(sym.long_paper_checks())"""),
md(r"""**Paper II** (resonance statistics): joint equidistribution at exact
resonances, reversal-window measure law
$\mathrm{meas}\{\lambda\in[X,2X]:t_{p_0}>a t_{p_1}\}\sim
\frac1{2a}\int_X^{2X}L_0/T_1$, Pareto(1) conditional law, limiting
last-zero density $\rho(s)=2/[\pi^2(J_0(e^{-s})^2+Y_0(e^{-s})^2)]$,
$s>-\log j_{01}$ (CDF at 0,100: $0.463448$, $0.995006$, verified;
density itself is Edelman–Kostlan), locked power-law example
suppressing reversals, Airy critical regime, arithmetic bounds.
Genuinely beyond Leander's single reversal example *if proofs hold*;
measure law is sampling-measure dependent (flagged in paper);
arithmetic theorem rests on a 2026 preprint — highest risk, not
assimilated as established.

**Paper III** (systems): first-moment criterion
$\int t\,\mathrm{tr}K\,dt<\infty$ for terminal family/escape,
return counting with multiplicity, Gram-rank finite-energy criterion,
three same-eigenvalue planar laws with different outcomes. Diagonal
check below (multiplicity-2 return, equal singular values).
**Paper IV** (coupled): unitary transport + symplectic connection,
uniform through eigenvalue crossings; rotating example
$M_c=\mathrm{diag}(1,4)$: $2M_c-[J,M_c]$ diag $(2,8)$, det $7>0$
(strictly decreasing stiffness), verified. III/IV extend scope to
systems; no scalar result here changes §§1–10."""),
code("""print('density CDF 0,100:', lp.last_zero_cdf(0), lp.last_zero_cdf(100))
print('reversal Pr eps~0.01:', lp.reversal_eps_probability(0.01))
print(lp.locked_example())
print(lp.diagonal_system_check())
print(lp.rotating_example())
print(lp.constant_matrix_connection())"""),
md(r"""**Verdict:** Paper I's varying-order correction and KT audit verify
and sharpen §10; Paper II's statistics and III/IV systems results are
potentially novel extensions, assimilated as *claimed, proof-unverified*
(AI-generated provenance); duplicates of Leander/§10 noted, no
contradictions found in checked formulas/numerics."""),

md(r"""## 12. Summary and honest limitations

- Renormalisation resums the secular term into WKB amplitude/phase; validity $\mu\ll1$,
  envelope error $\lesssim10^{-3}$ in the adiabatic window tested.
- Freeze-out: Krisner–Troy $t_*$ (integral condition, $\mu\approx1/2$, $\sim2$ rad left)
  precedes $t_{\mu=1}$ ($\mu=1$, $\sim1$ rad left);
  $t_*\sim\big(\tfrac{2}{p\varepsilon}\log\tfrac1\varepsilon\big)^{1/p}$ is leading-log only —
  use the exact integral condition for quantitative work, as in the table.
- Post-freeze-out: $x\sim a+bt$; bounded iff $b=0$ (codimension one; $B=0$ for $p=1$).
- **Limitations:** leading-order RG/WKB in §§1–8; the uniform inner approximation through the
  freeze-out layer is Leander's (§9, reproduced/verified here, not originated here;
  §10 remaining-phase form from ChatGPT/Grok efforts, equivalent, $O(\Delta_z/L)$ error;
  §11 Long Papers I–IV, varying-order correction verified, statistics/systems proof-unverified);
  $O(1)$ constants in zero counts depend on initial phase;
  **for $p<1$, $\mu(t)\to\infty$ as $t\to0$**: WKB is invalid in an initial non-adiabatic
  layer and only becomes valid after $\mu$ dips below 1; the phase integral is then a
  late-time phase budget, not a uniform approximation from $t=0$ (amplitude/phase matching
  across the initial layer is not done here); $p<1$ numerics are
  expensive because $\Phi(\infty)$ explodes as $\varepsilon^{-1/p}$; nothing here reproves
  Krisner–Troy's rigorous threshold — it identifies its scaling origin.

*References: Leander, coreyman317/aging-spring (2026), §9; ChatGPT share
cx_6b2df25898bc8191b29150092d6b3723 and Grok/Yev Marusenko
(generalized-aging-spring-renormalization-hlpu.pages.grok.bot), §10; Long, Hexagon
2612.07724v1–07727v1, §11; Cheng & Wu, Stud. Appl. Math. 49 (1970); Goldenfeld, Lectures on Phase
Transitions and the Renormalization Group (1992); Krisner & Troy, Discrete Contin. Dyn.
Syst. 46 (2026) 331–347; Strogatz, Asymptotics & Perturbation Methods lectures (Cornell).*"""),
]
nb.cells = cells
nbf.write(nb, "notebooks/aging_spring.ipynb")
print("written", len(cells), "cells")
