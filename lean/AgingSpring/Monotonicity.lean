import AgingSpring.Asymptotics

open MeasureTheory Set Filter Topology

namespace AgingSpring

theorem strictMonoOn_Ici_of_deriv_pos {x : ℝ → ℝ} (hx : Differentiable ℝ x)
    {T : ℝ} (h : ∀ t ≥ T, 0 < deriv x t) :
    StrictMonoOn x (Ici T) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici T) hx.continuous.continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  exact h t ht.le

theorem strictAntiOn_Ici_of_deriv_neg {x : ℝ → ℝ} (hx : Differentiable ℝ x)
    {T : ℝ} (h : ∀ t ≥ T, deriv x t < 0) :
    StrictAntiOn x (Ici T) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici T) hx.continuous.continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  exact h t ht.le

/-- **Eventual strict monotonicity, trichotomy form.**
Every solution is eventually strictly monotone, unless it decays to
`0` together with its derivative (the `a = b = 0` case of
`exists_asymptotic_line`, which for a nontrivial solution is excluded
by ODE uniqueness — not formalised here). -/
theorem eventually_strictMonoOn_or_strictAntiOn_or_tendsto_zero
    {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {x : ℝ → ℝ} (hx : IsSolution (stiffness ε p) x) :
    ∃ T, StrictMonoOn x (Ici T) ∨ StrictAntiOn x (Ici T)
      ∨ (Tendsto x atTop (𝓝 0) ∧ Tendsto (deriv x) atTop (𝓝 0)) := by
  obtain ⟨a, b, hmain, hderiv, -⟩ := exists_asymptotic_line hε hp hx
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · refine ⟨0, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · rw [hb] at hmain
        simpa [ha] using hmain
      · rw [hb] at hderiv
        exact hderiv
    · -- b = 0, a ≠ 0: x has the sign of a eventually, x'' the opposite
      -- sign, so x' is strictly monotone with limit 0, hence of constant
      -- strict sign eventually.
      rw [hb] at hmain hderiv
      simp only [zero_mul, sub_zero] at hmain
      have hx' : Differentiable ℝ (deriv x) :=
        fun t => (hx.2 t).differentiableAt
      have hderiv2 : ∀ t, deriv (deriv x) t = -(stiffness ε p t * x t) :=
        fun t => (hx.2 t).deriv
      rcases lt_or_gt_of_ne ha with ha' | ha'
      · -- a < 0: eventually x < a/2 < 0, x'' > 0, x' strictly increasing
        -- to 0, so x' < 0 eventually: x strictly decreasing.
        have hev : ∀ᶠ t in atTop, x t < a / 2 :=
          hmain.eventually (Iio_mem_nhds (by linarith))
        rw [eventually_atTop] at hev
        obtain ⟨T, hT⟩ := hev
        have hanti' : StrictMonoOn (deriv x) (Ici T) := by
          refine strictMonoOn_of_deriv_pos (convex_Ici T)
            hx'.continuous.continuousOn ?_
          intro t ht
          rw [interior_Ici] at ht
          rw [hderiv2 t]
          have hxt : x t < 0 := lt_trans (hT t ht.le) (by linarith)
          have : stiffness ε p t * x t < 0 :=
            mul_neg_of_pos_of_neg (stiffness_pos ε p t) hxt
          linarith
        refine ⟨T, Or.inr (Or.inl ?_)⟩
        refine strictAntiOn_Ici_of_deriv_neg hx.1 (fun t ht => ?_)
        by_contra hcon
        push_neg at hcon
        have hle : ∀ s ≥ t + 1, deriv x (t + 1) ≤ deriv x s := by
          intro s hs
          rcases eq_or_lt_of_le hs with h | h
          · rw [← h]
          · exact (hanti' (by show T ≤ t + 1; linarith)
              (by show T ≤ s; linarith) h).le
        have hpos : 0 < deriv x (t + 1) :=
          lt_of_le_of_lt hcon (hanti' (by show T ≤ t; exact ht)
            (by show T ≤ t + 1; linarith) (by linarith))
        have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hderiv
          (eventually_atTop.mpr ⟨t + 1, hle⟩)
        linarith
      · -- a > 0: symmetric, x strictly increasing eventually.
        have hev : ∀ᶠ t in atTop, a / 2 < x t :=
          hmain.eventually (Ioi_mem_nhds (by linarith))
        rw [eventually_atTop] at hev
        obtain ⟨T, hT⟩ := hev
        have hanti' : StrictAntiOn (deriv x) (Ici T) := by
          refine strictAntiOn_of_deriv_neg (convex_Ici T)
            hx'.continuous.continuousOn ?_
          intro t ht
          rw [interior_Ici] at ht
          rw [hderiv2 t]
          have hxt : 0 < x t := lt_trans (by linarith) (hT t ht.le)
          have : 0 < stiffness ε p t * x t :=
            mul_pos (stiffness_pos ε p t) hxt
          linarith
        refine ⟨T, Or.inl ?_⟩
        refine strictMonoOn_Ici_of_deriv_pos hx.1 (fun t ht => ?_)
        by_contra hcon
        push_neg at hcon
        have hle : ∀ s ≥ t + 1, deriv x s ≤ deriv x (t + 1) := by
          intro s hs
          rcases eq_or_lt_of_le hs with h | h
          · rw [← h]
          · exact (hanti' (by show T ≤ t + 1; linarith)
              (by show T ≤ s; linarith) h).le
        have hneg : deriv x (t + 1) < 0 :=
          lt_of_lt_of_le (hanti' (by show T ≤ t; exact ht)
            (by show T ≤ t + 1; linarith) (by linarith)) hcon
        have hlim := le_of_tendsto_of_tendsto hderiv tendsto_const_nhds
          (eventually_atTop.mpr ⟨t + 1, hle⟩)
        linarith
  · -- b ≠ 0: x' has the sign of b eventually.
    have hev : ∀ᶠ t in atTop, |deriv x t - b| < |b| / 2 := by
      have h := hderiv.eventually (Metric.ball_mem_nhds b
        (by positivity : (0 : ℝ) < |b| / 2))
      filter_upwards [h] with t ht
      rw [Real.dist_eq] at ht
      exact ht
    rw [eventually_atTop] at hev
    obtain ⟨T, hT⟩ := hev
    rcases lt_or_gt_of_ne hb with hb' | hb'
    · refine ⟨T, Or.inr (Or.inl ?_)⟩
      refine strictAntiOn_Ici_of_deriv_neg hx.1 (fun t ht => ?_)
      have h := hT t ht
      rw [abs_sub_lt_iff] at h
      have : |b| = -b := abs_of_neg hb'
      linarith [h.2]
    · refine ⟨T, Or.inl ?_⟩
      refine strictMonoOn_Ici_of_deriv_pos hx.1 (fun t ht => ?_)
      have h := hT t ht
      rw [abs_sub_lt_iff] at h
      have : |b| = b := abs_of_pos hb'
      linarith [h.1]

end AgingSpring
