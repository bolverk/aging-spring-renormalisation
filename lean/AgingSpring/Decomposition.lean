import AgingSpring.Principal

open MeasureTheory Set Filter Topology

namespace AgingSpring

/-- A function with derivative `0` on `(T, ∞)` is constant there. -/
theorem eq_of_hasDerivAt_eq_zero_Ioi {f : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t > T, HasDerivAt f 0 t) {u v : ℝ} (hu : T < u) (hv : T < v) :
    f u = f v := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Ioi T) (f := f) (f' := fun _ => 0) (C := 0)
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t _ => by simp) (convex_Ioi T) hu hv
  simp at h
  exact (eq_of_sub_eq_zero h).symm

/-- **Codimension-one decomposition on a tail.**
Every solution `x` decomposes on `(T, ∞)` as `x = a·B + b·y`, where
`B` is the principal solution (`B → 1`, `B > 1/2`) and
`y(t) = B(t) ∫_{T+1}^t B(s)^{-2} ds` is a second solution
(reduction of order).  The coefficient `b` is the (constant)
Wronskian `x'B - xB'`. -/
theorem exists_decomposition {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {x : ℝ → ℝ} (hx : IsSolution (stiffness ε p) x) :
    ∃ T ≥ 0, ∃ B y : ℝ → ℝ, Tendsto B atTop (𝓝 1)
      ∧ (∀ t ≥ T, 1 / 2 < B t)
      ∧ (∀ t > T, HasDerivAt (deriv B) (-(stiffness ε p t * B t)) t)
      ∧ (∀ t > T, HasDerivAt (deriv y) (-(stiffness ε p t * y t)) t)
      ∧ ∃ a b, ∀ t > T, x t = a * B t + b * y t := by
  obtain ⟨T, hT, B, hcontB, hlim, _heq, hpos, hB', hB''⟩ :=
    exists_principal_solution hε hp
  set t0 : ℝ := T + 1 with ht0def
  have ht0 : T < t0 := by rw [ht0def]; linarith
  set y : ℝ → ℝ := fun t => B t * ∫ s in t0..t, (B s)⁻¹ ^ 2 with hydef
  have hBne : ∀ t ≥ T, B t ≠ 0 :=
    fun t ht => ne_of_gt (lt_trans (by norm_num) (hpos t ht))
  have hinv_cont : ∀ t > T, ContinuousAt (fun s => (B s)⁻¹ ^ 2) t :=
    fun t ht => ((hcontB.continuousAt.inv₀ (hBne t ht.le)).pow 2)
  have hinv_meas : ∀ t > T, StronglyMeasurableAtFilter
      (fun s => (B s)⁻¹ ^ 2) (𝓝 t) volume :=
    fun t ht => ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      ((hcontB.continuousOn.inv₀
        (fun s hs => hBne s hs.le)).pow 2) t ht
  have hinv_int : ∀ t > T, IntervalIntegrable (fun s => (B s)⁻¹ ^ 2)
      volume t0 t := by
    intro t ht
    refine ContinuousOn.intervalIntegrable ?_
    refine ((hcontB.continuousOn.inv₀ (fun s hs => ?_)).pow 2)
    have hsT : T ≤ s := by
      have h1 : s ∈ Icc (min t0 t) (max t0 t) := hs
      have h2 : min t0 t > T := lt_min ht0 ht
      linarith [h1.1]
    exact hBne s hsT
  -- Wronskian is constant on (T, ∞)
  set W : ℝ → ℝ := fun t => deriv x t * B t - x t * deriv B t with hWdef
  have hWderiv : ∀ t > T, HasDerivAt W 0 t := by
    intro t ht
    have h1 := (hx.2 t).mul (hB' t ht)
    have h2 := ((hx.1 t).hasDerivAt).mul (hB'' t ht)
    have h := h1.sub h2
    refine h.congr_deriv ?_
    rw [(hB' t ht).deriv]
    ring
  set b : ℝ := W t0 with hbdef
  have hW : ∀ t > T, W t = b :=
    fun t ht => eq_of_hasDerivAt_eq_zero_Ioi hWderiv ht ht0
  refine ⟨T, hT, B, y, hlim, hpos, hB'', ?_, x t0 / B t0, b, ?_⟩
  · -- y'' = -q y on (T, ∞)
    intro t ht
    have hderiv_y : deriv y =ᶠ[𝓝 t] fun u =>
        deriv B u * (∫ s in t0..u, (B s)⁻¹ ^ 2) + (B u)⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have h1 : HasDerivAt y
          ((∫ s in Ici u, stiffness ε p s * B s)
              * (∫ s in t0..u, (B s)⁻¹ ^ 2)
            + B u * (B u)⁻¹ ^ 2) u :=
        (hB' u hu).mul (intervalIntegral.integral_hasDerivAt_right
          (hinv_int u hu)
          (hinv_meas u hu)
          (hinv_cont u hu))
      rw [h1.deriv, ← (hB' u hu).deriv]
      congr 1
      have hBu : B u ≠ 0 := hBne u hu.le
      field_simp
      ring
    have hderiv2 : HasDerivAt (fun u =>
        deriv B u * (∫ s in t0..u, (B s)⁻¹ ^ 2) + (B u)⁻¹)
        (-(stiffness ε p t * y t)) t := by
      have h1 := (hB'' t ht).mul
        (intervalIntegral.integral_hasDerivAt_right (hinv_int t ht)
          (hinv_meas t ht)
          (hinv_cont t ht))
      have h2 : HasDerivAt (fun u => (B u)⁻¹)
          (-(B t)⁻¹ ^ 2 * deriv B t) t := by
        have h := (hB' t ht).inv (hBne t ht.le)
        refine h.congr_deriv ?_
        have hBt : B t ≠ 0 := hBne t ht.le
        rw [← (hB' t ht).deriv]
        field_simp
      have h := h1.add h2
      refine h.congr_deriv ?_
      have hBt : B t ≠ 0 := hBne t ht.le
      simp only [hydef]
      field_simp
      ring
    exact hderiv2.congr_of_eventuallyEq hderiv_y
  · -- decomposition via (x/B)' = b / B²
    intro t ht
    have hderiv_div : ∀ u > T, HasDerivAt (fun v => x v / B v)
        (b * (B u)⁻¹ ^ 2) u := by
      intro u hu
      have h := ((hx.1 u).hasDerivAt).div (hB' u hu) (hBne u hu.le)
      refine h.congr_deriv ?_
      have hWu : deriv x u * B u - x u * deriv B u = b := hW u hu
      have hBu : B u ≠ 0 := hBne u hu.le
      rw [← (hB' u hu).deriv]
      field_simp
      linarith [hWu]
    have hconst : ∀ u > T, x u / B u - b * ∫ s in t0..u, (B s)⁻¹ ^ 2
        = x t0 / B t0 := by
      intro u hu
      have hderiv : ∀ v > T, HasDerivAt
          (fun w => x w / B w - b * ∫ s in t0..w, (B s)⁻¹ ^ 2) 0 v := by
        intro v hv
        have h1 := hderiv_div v hv
        have h2 : HasDerivAt (fun w => b * ∫ s in t0..w, (B s)⁻¹ ^ 2)
            (b * (B v)⁻¹ ^ 2) v :=
          (intervalIntegral.integral_hasDerivAt_right (hinv_int v hv)
            (hinv_meas v hv)
            (hinv_cont v hv)).const_mul b
        have h := h1.sub h2
        refine h.congr_deriv ?_
        ring
      have h := eq_of_hasDerivAt_eq_zero_Ioi hderiv hu ht0
      simpa using h
    have h := hconst t ht
    have hBt : B t ≠ 0 := hBne t ht.le
    have hBt0 : B t0 ≠ 0 := hBne t0 ht0.le
    simp only [hydef]
    field_simp at h ⊢
    linarith [h]

end AgingSpring
