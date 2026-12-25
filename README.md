# The aging spring: renormalisation, time scales, and freeze-out

SymPy-assisted renormalisation (Goldenfeld) analysis of the generalised
aging-spring problem, following Steven Strogatz's challenge:

$$x'' + e^{-\varepsilon t^p}x = 0,\qquad t\ge0,\ \varepsilon>0,\ p>0.$$

**Deliverable:** [`notebooks/aging_spring.ipynb`](notebooks/aging_spring.ipynb)
(executed, with plots and tables). Iceberg method: all logic lives in the
`aging_spring/` package; the notebook calls it and renders the exposition.

## Headline results

- **Finite phase budget:** $\Phi(\infty)=\Gamma(1+1/p)(2/\varepsilon)^{1/p}<\infty$
  for all $p>0$ — finitely many oscillations, $\approx\Phi(\infty)/\pi$ zeros.
- **Naive perturbation** fails at $t_{\rm naive}\sim\varepsilon^{-1/(p+1)}$ (secular term
  $\varepsilon t^{p+1}\sin t/(2(p+1))$, leading resonant part); Goldenfeld renormalisation
  (explicit $\tau$-absorption + RG flow, SymPy-checked) resums the amplitude exactly to the
  WKB factor $e^{\varepsilon t^p/4}$ and the phase to $O(\varepsilon)$; full WKB:
  $x\approx A_0 e^{\varepsilon t^p/4}\cos(\Phi(t)+\phi_0)$, $\Phi'=\omega$.
- **Freeze-out:** the Krisner–Troy threshold $t_*$,
  $\int_{t_*}^\infty e^{-\varepsilon\eta^p}(\eta-t_*)d\eta=1$, sits at
  $\mu=|\omega'|/\omega^2\approx1/2$ ($\sim$2 radians of phase left) and precedes
  $t_{\mu=1}$ ($\mu=1$, $\sim$1 radian left) — distinct scales, both tabulated.
  Leading-log only: $t_*\sim\big(\tfrac{2}{p\varepsilon}\log\tfrac1\varepsilon\big)^{1/p}$
  as $\varepsilon\to0$; quantitative values use the exact integral condition.
  For small $\varepsilon$, moderate $p$ this is well after the stiffness time
  $\varepsilon^{-1/p}$ (not uniform in large $p$).
- **Afterwards** $x\sim a+bt$; bounded solutions are codimension-one
  ($p=1$: $x=AJ_0(z)+BY_0(z)$, bounded iff $B=0$).
- **Sharp threshold (Leander, reproduced):** notebook §9 independently
  verifies Corey Leander's (coreyman317) sharp threshold $t_{\rm sharp}$
  (last zero of bounded $B$, $B(\infty)=1$; distinct from Krisner–Troy
  $t_*^{\rm KT}$, $\approx0.37\Delta$ later asymptotically), Bessel inner
  layer $t_{\rm sharp}=T+\Delta[z_0-c_*\sigma+O(U^{-2})]$, final-velocity
  formula, ordering-reversal example and large-$p$ snap — Table 1, constants
  and reversal all reproduce. Attribution/licence note in §9; origination
  is Leander's, verification ours.
- **Remaining-phase formulation (ChatGPT/Grok, verified):** notebook §10
  checks the $z(t)=\int_t^\infty\omega$ centre $z(T)=1$, width
  $\Delta_z=T/(pL)$, layer $X_{ss}+e^{-2s}X=0$,
  $t_{\rm sharp}=T-\Delta_z\ln j_{01}+O(\Delta_z/L)$ from a ChatGPT share
  and Yev Marusenko's Grok page. Equivalent to Leander (cleaner centre,
  no $\sigma$ correction); their KT improvement $0.18433\Delta_z$ equals
  Leander's $0.36866\Delta_L$ because $\Delta_z/\Delta_L\to2$ (exact at
  $p=1$). Exact zero count is Prüfer-tautological
  ($N=\lceil\Phi_\infty/\pi\rceil$ fails at moderate $\varepsilon$);
  bounded-case spacing $\Delta\Phi_\infty\to\pi$, not exactly $\pi$.

- **Long Papers I–IV (assimilated):** notebook §11 verifies Christopher
  Long's varying-order Bessel connection first correction
  ($\mathcal C\simeq0.1867155315$, sharper than §10, KT audit bracket
  reproduced), Paper II last-zero density/reversal law, and III/IV
  systems/coupled examples. AI-generated, no human verification claimed
  in papers; statistics/systems theorems assimilated as claimed,
  proof-unverified. Attribution in §11.

## Lean formalisation

[`lean/`](lean/) — Lean 4 + Mathlib (pinned `v4.15.0`) formalisation
of core qualitative results. No `sorry`/`admit`/extra axioms anywhere
in the Lean sources; headline theorems depend only on `propext`,
`Classical.choice`, `Quot.sound` (`#print axioms`-checked). Full
inventory, exact statements, and build instructions:
[`lean/README.md`](lean/README.md).

| Result | Status |
|---|---|
| ODE setup `x'' + e^{-εt^p}x = 0`, Taylor integral remainder | ✅ proved |
| Krisner–Troy criterion `M(T) < 1` ⇒ no two genuine zeros after `T` | ✅ proved |
| Exact Krisner–Troy threshold: `M` continuous, strictly decreasing, `M(T) → 0`; `M(T*) = 1` solvable unless `M(0) < 1` | ✅ proved |
| Finite oscillation (eventual nonoscillation) | ✅ proved |
| Phase budget `∫₀^∞ e^{-(ε/2)t^p}dt = Γ(1+1/p)(2/ε)^{1/p}` | ✅ proved |
| Asymptotics `x(t) - bt → a`, `x'(t) → b`; bounded on a tail iff `b = 0` | ✅ proved |
| Eventual strict monotonicity | ✅ trichotomy form (strictly monotone eventually, unless `x, x' → 0`); Krisner–Troy zero-forces-monotonicity form ❌ not yet |
| Principal bounded solution `B → 1` | ✅ existence on a tail `[T,∞)` (Volterra contraction; `B > 1/2`, `B'' = -qB` for `t > T`); extension to all of `ℝ` ❌ |
| Codimension-one decomposition `x = aB + by` on a tail (reduction of order, `b` = Wronskian) | ✅ proved |
| Leander sharp threshold / inner layer / reversal / snap | ❌ not formalised (notebook §9 reproduction only) |
| `p = 1` Bessel `x = AJ₀(z) + BY₀(z)` | ❌ Mathlib `v4.15.0` has no Bessel API |
| RG/WKB asymptotics, time-scale formulae, zero count `≈ Φ(∞)/π` | ❌ not formalised (SymPy/numerics only) |

Attribution: Cheng–Wu (1970), Krisner–Troy (2026), and Corey
Leander's sharp-threshold work (no licence in that repo; restated for
verification, no text/code copied — see `lean/README.md`).

## Literature

[`docs/literature_review.md`](docs/literature_review.md) — result-by-result
comparison with Cheng–Wu (1970), Krisner–Troy (2026), Chen–Goldenfeld–Oono RG,
and classical nonoscillation/WKB theory. Short version: all qualitative
results are known/textbook or in Krisner–Troy; the contribution here is the
RG treatment and explicit timescale relations, not new theorems.

## Run

```sh
pip install -r requirements.txt
jupyter notebook notebooks/aging_spring.ipynb
# rebuild + execute from scratch:
python build_notebook.py
jupyter nbconvert --to notebook --execute --inplace notebooks/aging_spring.ipynb
python -m pytest tests/ -q
```

## Layout

- `aging_spring/symbolic_checks.py` — SymPy-verified derivations
- `aging_spring/numerics.py` — integration, time scales, sweeps, bounded solutions
- `aging_spring/sharp_threshold.py` — reproduction/verification of Leander's sharp threshold, inner layer, reversal, snap
- `aging_spring/remaining_phase.py` — verification of ChatGPT/Grok remaining-phase formulation, $\Delta$ reconciliation
- `aging_spring/long_papers.py` — verification of Long Papers I–IV
- `aging_spring/plots.py` — figures
- `build_notebook.py` — regenerates the notebook
- `tests/` — sanity tests for the scaling claims
- `lean/` — Lean 4 + Mathlib formalisation (see `lean/README.md`)
