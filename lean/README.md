# Lean 4 formalisation of aging-spring results

Formalisation, in Lean 4 + Mathlib (pinned: Lean `v4.15.0`, Mathlib
`v4.15.0`), of core qualitative results for the generalised aging spring

$$x'' + e^{-\varepsilon t^p} x = 0, \qquad \varepsilon > 0,\ p > 0.$$

**Honesty contract.** Everything in `AgingSpring/` is fully proved:
there is no `sorry`, `admit`, or extra `axiom` anywhere in the Lean
sources (grep them). The headline theorems were checked with
`#print axioms` and depend only on the standard Mathlib axioms
`propext`, `Classical.choice`, `Quot.sound`. Results that are *not*
formalised are listed as such below — they are not stated with
`sorry` and are not claimed.

## What is proved (kernel-checked)

| Result | Lean name | File |
|---|---|---|
| ODE setup: stiffness `q(t) = exp(-ε·|t|^p)` (even extension; equation studied for `t ≥ 0`), classical solutions `x'' + qx = 0` | `stiffness`, `IsSolution` | `AgingSpring/Basic.lean` |
| Taylor expansion with integral remainder (both directions) | `taylor_integral`, `taylor_forward` | `Basic.lean`, `Asymptotics.lean` |
| Krisner–Troy nonoscillation criterion: if `M(T) = ∫_T^∞ (s-T)q(s) ds < 1` and `q ≥ 0` on `[T,∞)`, two zeros after `T` force `x ≡ 0` between them | `eq_zero_on_Icc_of_ktMoment_lt_one` | `Basic.lean` |
| Super-polynomial decay / integrability of `s^k e^{-ε s^p}` for every real `k ≥ 0` | `stiffness_le`, `integrableOn_Ioi_zero_rpow_mul_stiffness` | `AgingSpring/Stiffness.lean` |
| The Krisner–Troy moment is eventually `< 1` | `exists_ktMoment_stiffness_lt_one` | `Stiffness.lean` |
| **Finite oscillation:** some `T ≥ 0` after which no solution has two zeros with a nonzero value between them | `aging_spring_finite_oscillation` | `Stiffness.lean` |
| **Finite phase budget, exact value:** `∫_0^∞ e^{-(ε/2)t^p} dt = Γ(1+1/p)(2/ε)^{1/p}` | `integral_exp_neg_half_mul_rpow` | `AgingSpring/PhaseBudget.lean` |
| At most linear growth of every solution | `exists_linear_bound` | `AgingSpring/Asymptotics.lean` |
| **Asymptotic line:** every solution has `x(t) - bt → a` and `x'(t) → b` for some `a, b`, and is bounded on a tail iff `b = 0` | `exists_asymptotic_line` | `Asymptotics.lean` |
| **Eventual strict monotonicity (trichotomy):** every solution is eventually strictly monotone, unless `x → 0` and `x' → 0` | `eventually_strictMonoOn_or_strictAntiOn_or_tendsto_zero` | `AgingSpring/Monotonicity.lean` |
| **Principal solution:** ∃ `T ≥ 0`, `B` with `B(t) → 1`, `B > 1/2` on `[T,∞)`, Volterra equation `B(t) = 1 - ∫_t^∞ (s-t)q(s)B(s)ds` for `t ≥ T`, `B'(t) = ∫_t^∞ qB`, `B''(t) = -q(t)B(t)` for `t > T` (Banach fixed point of the Volterra operator, contraction factor `M(T) < 1/3`) | `exists_principal_solution`, `contractingWith_volterraOp` | `AgingSpring/Principal.lean` |
| **Codimension-one decomposition on a tail:** every solution `x = a·B + b·y` on `(T, ∞)`, `y(t) = B(t)∫_{T+1}^t B(s)^{-2}ds` a second solution, `b` the constant Wronskian `x'B - xB'` | `exists_decomposition` | `AgingSpring/Decomposition.lean` |
| **Exact Krisner–Troy threshold:** `M(T) = ∫_T^∞ (s-T)e^{-εs^p}ds` is continuous and strictly decreasing on `[0,∞)`, `M(T) → 0`, and either `M(0) < 1` or `M(T*) = 1` for some `T* ≥ 0` (unique, by strict decrease) | `continuousOn_ktMoment`, `strictAntiOn_ktMoment`, `tendsto_ktMoment_atTop`, `exists_ktMoment_eq_one_or_lt_one` | `AgingSpring/Threshold.lean` |

Notes on the exact statements (read them before citing):

- Finite oscillation is proved in the form "no two zeros after `T`
  with a nonzero value between them". Eventual strict monotonicity is
  proved in trichotomy form (the exceptional case is `a = b = 0`,
  i.e. `x, x' → 0`; excluding it for nontrivial solutions needs ODE
  uniqueness, not formalised here). The strict Krisner–Troy form
  (a zero after their `t*` forces eventual strict monotonicity and
  `|x'| → v > 0`) is **not** yet formalised.
- `exists_asymptotic_line` gives, for each given solution, the
  constants `a, b` and the bounded-iff-`b = 0` criterion.
  `exists_principal_solution` proves a principal solution `B → 1`
  exists on a tail `[T, ∞)` (extended constantly below `T`, so it is
  a solution of the ODE only for `t > T`).
  `exists_decomposition` proves `x = aB + by` on a tail for every
  solution `x`. Neither extends `B` to a solution on all of `ℝ`
  (that needs ODE existence/uniqueness, not formalised here), and
  the identification of `b` with the asymptotic slope in
  `exists_asymptotic_line` is not formalised.
- The Krisner–Troy threshold is formalised as a criterion, eventual
  applicability, and exact threshold existence/uniqueness
  (`M(T*) = 1`, unless `M(0) < 1` already). The asymptotic location
  of `T*` (leading-log formula) is not formalised.

## What is not formalised

- Extension of the principal solution to all of `ℝ`, and
  identification of the Wronskian coefficient `b` with the
  asymptotic slope.
- Leander's sharp threshold characterisation (last zero of `B`, no
  double crossing after it, gap to the Krisner–Troy threshold,
  uniform Bessel inner layer, `O(U^{-2})` formulae, ordering
  reversal, large-`p` snap). These are reproduced numerically /
  symbolically in the notebook (§9); their proofs are **not**
  kernel-checked.
- `p = 1` Bessel representation `x = A J₀(z) + B Y₀(z)`, bounded iff
  `B = 0`. Mathlib at the pinned version has no Bessel `J₀`/`Y₀` API
  (no `besselJ`/`besselY` in `v4.15.0`); formalising this needs
  defining the functions (e.g. by power series) and proving the
  needed properties from scratch.
- RG/WKB asymptotics and the explicit time-scale formulae
  (`t_naive`, `t_{μ=1}`, leading-log `t*`), and zero-count
  asymptotics `≈ Φ(∞)/π`. These are asymptotic statements, currently
  supported by the SymPy/numerical work in the notebook, not by Lean.

## Build

Requires [elan](https://github.com/leanprover/elan). From this
directory:

```sh
lake exe cache get   # download Mathlib oleans
lake build
```

`.lake/` (build artefacts and downloaded dependencies) is gitignored;
only Lean sources, `lakefile.lean`, `lean-toolchain`, and
`lake-manifest.json` are committed.

Verification note: `lake build` passes (2182 jobs, including all
`AgingSpring` modules; one unused-variable linter warning in
`Threshold.lean`). In the environment where this was developed the
Mathlib cache traces did not match, so the first `lake build`
rebuilt the needed Mathlib modules from source before succeeding;
a fresh clone following the two commands above should use the
downloaded cache instead. The headline theorems were additionally
checked module by module with `lake env lean` and `#print axioms`.

## Attribution

- Cheng & Wu, "An aging spring", *Stud. Appl. Math.* 49 (1970)
  183–185 — original `p = 1` analysis (Bessel solution, finite
  oscillations, `x ~ At + B`).
- Krisner & Troy, "New Insights into the Behavior of the Classic
  Aging Spring Problem", *Discrete Contin. Dyn. Syst.* 46 (2026)
  331–347, doi:10.3934/dcds.2025102 — general-`p` threshold criterion
  formalised above.
- Corey Leander (coreyman317), *When does an aging spring stop
  oscillating?* (https://github.com/coreyman317/aging-spring) —
  sharp threshold and inner-layer results, reproduced in notebook §9.
  That repository has no licence file; no text or code from it is
  copied here — results are restated for verification, all code is
  ours, and origination is Leander's.
