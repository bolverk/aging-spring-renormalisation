import AgingSpring.Stiffness

open MeasureTheory Set Filter Topology

namespace AgingSpring

/-- **Finite phase budget, exact value.**
`∫₀^∞ e^{-(ε/2) t^p} dt = Γ(1 + 1/p) (2/ε)^{1/p}` for `ε, p > 0`.
This is `∫₀^∞ ω(t) dt` for `ω = e^{-ε t^p / 2}`. -/
theorem integral_exp_neg_half_mul_rpow {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∫ t in Ioi 0, Real.exp (-(ε / 2) * t ^ p)
      = Real.Gamma (1 + 1 / p) * (2 / ε) ^ (1 / p) := by
  set a : ℝ := ε / 2 with ha
  have ha0 : 0 < a := by positivity
  -- substitution u = t^p via integral_comp_rpow_Ioi
  have hsub := integral_comp_rpow_Ioi
    (fun y => (1 / p) * y ^ (1 / p - 1) * Real.exp (-(a * y))) hp.ne'
  have hLHS : (∫ x in Ioi 0, (|p| * x ^ (p - 1)) •
        ((1 / p) * (x ^ p) ^ (1 / p - 1) * Real.exp (-(a * x ^ p))))
      = ∫ t in Ioi 0, Real.exp (-(a) * t ^ p) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hx
    have hpow : (x ^ p) ^ (1 / p - 1) = x ^ (1 - p) := by
      rw [← Real.rpow_mul hx0.le]
      congr 1
      field_simp
    simp only []
    rw [hpow, abs_of_pos hp, smul_eq_mul]
    have hmul : x ^ (p - 1) * x ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hx0]
      simp
    calc p * x ^ (p - 1) * (1 / p * x ^ (1 - p) * Real.exp (-(a * x ^ p)))
        = (p * (1 / p)) * (x ^ (p - 1) * x ^ (1 - p))
            * Real.exp (-(a * x ^ p)) := by ring
      _ = Real.exp (-(a * x ^ p)) := by
          rw [hmul, mul_one, mul_one_div_cancel hp.ne', one_mul]
      _ = Real.exp (-a * x ^ p) := by ring_nf
  rw [hLHS] at hsub
  rw [hsub]
  simp only []
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := 1 / p) (r := a) (by positivity) ha0
  have hcongr : (∫ y in Ioi 0, (1 / p) * y ^ (1 / p - 1) * Real.exp (-(a * y)))
      = (1 / p) * ∫ y in Ioi 0, y ^ (1 / p - 1) * Real.exp (-(a * y)) := by
    rw [← smul_eq_mul, ← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    simp [smul_eq_mul]
    ring
  rw [hcongr, hgamma]
  have hGamma : Real.Gamma (1 + 1 / p) = (1 / p) * Real.Gamma (1 / p) := by
    have h := Real.Gamma_add_one (s := 1 / p) (by positivity)
    rw [add_comm] at h
    rw [h]
  rw [hGamma, ha]
  have h2 : (1 / (ε / 2) : ℝ) = 2 / ε := by field_simp
  rw [h2]
  ring

/-- The phase budget is finite (integrability form). -/
theorem integrableOn_exp_neg_half_mul_rpow {ε p : ℝ}
    (hε : 0 < ε) (hp : 0 < p) :
    IntegrableOn (fun t => Real.exp (-(ε / 2) * t ^ p)) (Ioi 0) := by
  have h := integrableOn_stiffness (ε := ε / 2) (p := p) (by positivity) hp
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  rw [stiffness_of_nonneg ht.le]

end AgingSpring
