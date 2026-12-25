import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open MeasureTheory Set intervalIntegral Filter Topology

namespace AgingSpring

/-- Stiffness of the generalised aging spring, extended evenly to `t < 0`
(the equation is studied for `t ≥ 0`). -/
noncomputable def stiffness (ε p t : ℝ) : ℝ := Real.exp (-ε * |t| ^ p)

/-- A classical solution of `x'' + q x = 0` on all of `ℝ`. -/
def IsSolution (q x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ ∀ t, HasDerivAt (deriv x) (-(q t * x t)) t

/-- Krisner–Troy moment `M(T) = ∫_T^∞ (s - T) q(s) ds`. -/
noncomputable def ktMoment (q : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ s in Ici T, (s - T) * q s

theorem stiffness_pos (ε p t : ℝ) : 0 < stiffness ε p t :=
  Real.exp_pos _

theorem stiffness_of_nonneg {ε p t : ℝ} (ht : 0 ≤ t) :
    stiffness ε p t = Real.exp (-ε * t ^ p) := by
  simp [stiffness, abs_of_nonneg ht]

/-- Taylor expansion with integral remainder:
`x a = x c + (a - c) x' c - ∫_a^c (s - a) q(s) x(s) ds`. -/
theorem taylor_integral {q x : ℝ → ℝ} (hq : Continuous q) (hx : IsSolution q x)
    (a c : ℝ) :
    x a = x c + (a - c) * deriv x c
      - ∫ s in a..c, (s - a) * (q s * x s) := by
  have hF : ∀ s, HasDerivAt (fun s => x s + (a - s) * deriv x s)
      ((s - a) * (q s * x s)) s := by
    intro s
    have h1 : HasDerivAt x (deriv x s) s := (hx.1 s).hasDerivAt
    have h2 : HasDerivAt (fun s => a - s) (-1) s := by
      simpa using (hasDerivAt_const s a).sub (hasDerivAt_id s)
    have h3 := h1.add (h2.mul (hx.2 s))
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun s => (s - a) * (q s * x s)) volume a c :=
    ((continuous_id.sub continuous_const).mul (hq.mul hx.1.continuous)).intervalIntegrable a c
  have h := integral_eq_sub_of_hasDerivAt (f := fun s => x s + (a - s) * deriv x s)
    (f' := fun s => (s - a) * (q s * x s)) (fun s _ => hF s) hint
  simp only [] at h
  linarith [h]

/-- **Nonoscillation criterion (Krisner–Troy form).**
If `M(T) = ∫_T^∞ (s-T) q(s) ds < 1` and `q ≥ 0` on `[T, ∞)`, then a solution
cannot have two zeros `a < b` in `[T, ∞)` with a nonzero value between them:
it vanishes on the whole interval `[a, b]`. -/
theorem eq_zero_on_Icc_of_ktMoment_lt_one {q x : ℝ → ℝ} {T a b : ℝ}
    (hq : Continuous q) (hx : IsSolution q x)
    (hqnn : ∀ s ≥ T, 0 ≤ q s)
    (hint : IntegrableOn (fun s => (s - T) * q s) (Ici T))
    (hM : ktMoment q T < 1)
    (haT : T ≤ a) (hab : a < b) (hxa : x a = 0) (hxb : x b = 0) :
    ∀ t ∈ Icc a b, x t = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨d, hd, hxd⟩ := hcon
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) (hx.1.continuous.abs.continuousOn)
  have hmax' : ∀ t ∈ Icc a b, |x t| ≤ |x c| := fun t ht => hmax ht
  have hcpos : 0 < |x c| :=
    lt_of_le_of_ne (abs_nonneg _) (by
      intro h
      exact hxd (abs_eq_zero.mp (le_antisymm (h ▸ hmax' d hd) (abs_nonneg _))))
  have hac : a < c := by
    rcases eq_or_lt_of_le hc.1 with h | h
    · exfalso; rw [← h, hxa] at hcpos; simp at hcpos
    · exact h
  have hcb : c < b := by
    rcases eq_or_lt_of_le hc.2 with h | h
    · exfalso; rw [h, hxb] at hcpos; simp at hcpos
    · exact h
  have hderiv : deriv x c = 0 := by
    have hmem : Ioo a b ∈ 𝓝 c := Ioo_mem_nhds hac hcb
    rcases le_or_lt 0 (x c) with hsign | hsign
    · have hloc : IsLocalMax x c := by
        filter_upwards [hmem] with t ht
        exact le_trans (le_abs_self _) (abs_of_nonneg hsign ▸ hmax' t ⟨ht.1.le, ht.2.le⟩)
      exact hloc.hasDerivAt_eq_zero (hx.1 c).hasDerivAt
    · have hloc : IsLocalMin x c := by
        filter_upwards [hmem] with t ht
        have h1 := hmax' t ⟨ht.1.le, ht.2.le⟩
        rw [abs_of_neg hsign] at h1
        linarith [neg_abs_le (x t)]
      exact hloc.hasDerivAt_eq_zero (hx.1 c).hasDerivAt
  have htay := taylor_integral hq hx a c
  rw [hxa, hderiv] at htay
  simp at htay
  have hxc : x c = ∫ s in a..c, (s - a) * (q s * x s) := by linarith [htay]
  have hbound : |x c| ≤ |x c| * ktMoment q T := by
    have step1 : |x c| ≤ ∫ s in a..c, (s - a) * q s * |x c| := by
      calc |x c| = |∫ s in a..c, (s - a) * (q s * x s)| := by rw [hxc]
        _ ≤ ∫ s in a..c, |(s - a) * (q s * x s)| := by
            simpa [Real.norm_eq_abs, abs_mul] using
              intervalIntegral.norm_integral_le_integral_norm
                (f := fun s => (s - a) * (q s * x s)) hac.le
        _ ≤ ∫ s in a..c, (s - a) * q s * |x c| := by
            apply intervalIntegral.integral_mono_on hac.le
            · exact ((continuous_id.sub continuous_const).mul
                (hq.mul hx.1.continuous)).abs.intervalIntegrable a c
            · exact (((continuous_id.sub continuous_const).mul hq).mul
                continuous_const).intervalIntegrable a c
            · intro s hs
              have hsT : T ≤ s := le_trans haT hs.1
              have hsa : 0 ≤ s - a := by linarith [hs.1]
              rw [abs_mul, abs_mul, abs_of_nonneg hsa, abs_of_nonneg (hqnn s hsT)]
              have hle : |x s| ≤ |x c| := hmax' s ⟨hs.1, le_trans hs.2 hcb.le⟩
              calc (s - a) * (q s * |x s|) = ((s - a) * q s) * |x s| := by ring
                _ ≤ ((s - a) * q s) * |x c| :=
                    mul_le_mul_of_nonneg_left hle (mul_nonneg hsa (hqnn s hsT))
                _ = (s - a) * q s * |x c| := by ring
    have step2 : ∫ s in a..c, (s - a) * q s * |x c|
        = |x c| * ∫ s in a..c, (s - a) * q s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      ring
    have step3 : ∫ s in a..c, (s - a) * q s ≤ ktMoment q T := by
      have hIcc : ∫ s in a..c, (s - a) * q s
          = ∫ s in Icc a c, (s - a) * q s := by
        rw [intervalIntegral.integral_of_le hac.le]
        exact integral_Icc_eq_integral_Ioc.symm
      rw [hIcc, ktMoment]
      refine le_trans ?_ (setIntegral_mono_set (s := Icc a c) hint ?_ ?_)
      · apply setIntegral_mono_on
        · exact (((continuous_id.sub continuous_const).mul hq).integrableOn_Icc)
        · exact (((continuous_id.sub continuous_const).mul hq).integrableOn_Icc)
        · exact measurableSet_Icc
        · intro s hs
          have hsT : T ≤ s := le_trans haT hs.1
          exact mul_le_mul_of_nonneg_right (by linarith) (hqnn s hsT)
      · refine ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => ?_)
        exact mul_nonneg (by have hs' : T ≤ s := hs; linarith) (hqnn s hs)
      · exact ae_of_all volume (fun s hs => le_trans haT hs.1)
    calc |x c| ≤ |x c| * ∫ s in a..c, (s - a) * q s := step2 ▸ step1
      _ ≤ |x c| * ktMoment q T := mul_le_mul_of_nonneg_left step3 (abs_nonneg _)
  have hlt : |x c| * ktMoment q T < |x c| := by
    calc |x c| * ktMoment q T < |x c| * 1 := mul_lt_mul_of_pos_left hM hcpos
      _ = |x c| := mul_one _
  linarith

end AgingSpring
