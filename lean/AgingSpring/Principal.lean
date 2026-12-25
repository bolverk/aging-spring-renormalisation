import AgingSpring.Threshold
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting

open MeasureTheory Set Filter Topology BoundedContinuousFunction

namespace AgingSpring

/-- Extension of a function on `Ici T` to `ℝ` by constancy below `T`. -/
noncomputable def extendFrom (T : ℝ) (B : Ici T →ᵇ ℝ) : ℝ → ℝ :=
  fun s => B ⟨max s T, le_max_right s T⟩

theorem extendFrom_of_ge {T : ℝ} (B : Ici T →ᵇ ℝ) {s : ℝ} (hs : T ≤ s) :
    extendFrom T B s = B ⟨s, hs⟩ := by
  simp [extendFrom, max_eq_left hs]

theorem continuous_extendFrom {T : ℝ} (B : Ici T →ᵇ ℝ) :
    Continuous (extendFrom T B) :=
  B.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)

theorem norm_extendFrom_le {T : ℝ} (B : Ici T →ᵇ ℝ) (s : ℝ) :
    ‖extendFrom T B s‖ ≤ ‖B‖ :=
  norm_coe_le_norm _ _

/-- `s * q(s) * B(s)` and `q(s) * B(s)` are integrable on `(0, ∞)`
for bounded `B`. -/
theorem integrableOn_mul_extendFrom {ε p T : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (B : Ici T →ᵇ ℝ) :
    IntegrableOn (fun s => s * stiffness ε p s * extendFrom T B s) (Ioi 0)
      ∧ IntegrableOn (fun s => stiffness ε p s * extendFrom T B s) (Ioi 0) := by
  constructor
  · refine ((integrableOn_id_mul_stiffness hε hp).const_mul ‖B‖).mono' ?_ ?_
    · exact ((continuous_id.mul (continuous_stiffness hp.le)).mul
        (continuous_extendFrom B)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hs.le, abs_of_pos (stiffness_pos ε p s)]
      calc s * stiffness ε p s * |extendFrom T B s|
          ≤ s * stiffness ε p s * ‖B‖ :=
            mul_le_mul_of_nonneg_left
              (by have h := norm_extendFrom_le B s
                  rwa [Real.norm_eq_abs] at h)
              (mul_nonneg hs.le (stiffness_pos ε p s).le)
        _ = ‖B‖ * (s * stiffness ε p s) := by ring
  · refine ((integrableOn_stiffness hε hp).const_mul ‖B‖).mono' ?_ ?_
    · exact ((continuous_stiffness hp.le).mul
        (continuous_extendFrom B)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stiffness_pos ε p s)]
      calc stiffness ε p s * |extendFrom T B s|
          ≤ stiffness ε p s * ‖B‖ :=
            mul_le_mul_of_nonneg_left
              (by have h := norm_extendFrom_le B s
                  rwa [Real.norm_eq_abs] at h)
              (stiffness_pos ε p s).le
        _ = ‖B‖ * stiffness ε p s := by ring

theorem ktMoment_le_of_le {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) :
    ktMoment (stiffness ε p) t ≤ ktMoment (stiffness ε p) T := by
  rcases eq_or_lt_of_le hTt with h | h
  · rw [← h]
  · exact (strictAntiOn_ktMoment hε hp hT (le_trans hT hTt) h).le

/-- Norm bound for the Volterra integral against a bounded factor. -/
theorem norm_integral_ktMoment_mul_le {ε p t K : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (ht : 0 ≤ t) {D : ℝ → ℝ} (hD : Continuous D) (hK : ∀ s, ‖D s‖ ≤ K) :
    ‖∫ s in Ici t, (s - t) * stiffness ε p s * D s‖
      ≤ K * ktMoment (stiffness ε p) t := by
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK t)
  have hint : IntegrableOn (fun s => (s - t) * stiffness ε p s * D s)
      (Ici t) := by
    refine ((integrableOn_ktMoment_integrand hε hp ht).const_mul K).mono' ?_ ?_
    · exact (((continuous_id.sub continuous_const).mul
        (continuous_stiffness hp.le)).mul hD).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => ?_)
      have hs' : t ≤ s := hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - t),
        abs_of_pos (stiffness_pos ε p s)]
      calc (s - t) * stiffness ε p s * |D s|
          ≤ (s - t) * stiffness ε p s * K :=
            mul_le_mul_of_nonneg_left
              (by have h := hK s; rwa [Real.norm_eq_abs] at h)
              (mul_nonneg (by linarith) (stiffness_pos ε p s).le)
        _ = K * ((s - t) * stiffness ε p s) := by ring
  calc ‖∫ s in Ici t, (s - t) * stiffness ε p s * D s‖
      ≤ ∫ s in Ici t, ‖(s - t) * stiffness ε p s * D s‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ici t, K * ((s - t) * stiffness ε p s) := by
        refine setIntegral_mono_on hint.norm ?_ measurableSet_Ici
          (fun s hs => ?_)
        · exact (integrableOn_ktMoment_integrand hε hp ht).const_mul K
        · have hs' : t ≤ s := hs
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - t),
            abs_of_pos (stiffness_pos ε p s)]
          calc (s - t) * stiffness ε p s * |D s|
              ≤ (s - t) * stiffness ε p s * K :=
                mul_le_mul_of_nonneg_left
                  (by have h := hK s; rwa [Real.norm_eq_abs] at h)
                  (mul_nonneg (by linarith) (stiffness_pos ε p s).le)
            _ = K * ((s - t) * stiffness ε p s) := by ring
    _ = K * ktMoment (stiffness ε p) t := by
        rw [ktMoment, ← smul_eq_mul (α := ℝ) (a := K)
          (a' := ∫ s in Ici t, (s - t) * stiffness ε p s),
          ← MeasureTheory.integral_smul]
        refine setIntegral_congr_fun measurableSet_Ici (fun s _ => ?_)
        simp [smul_eq_mul]

/-- The Volterra operator `B ↦ 1 - ∫_t^∞ (s-t) q(s) B(s) ds` on
bounded continuous functions on `[T, ∞)`. -/
noncomputable def volterraOp {ε p T : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hT : 0 ≤ T) (B : Ici T →ᵇ ℝ) : Ici T →ᵇ ℝ :=
  mkOfBound ⟨fun t => 1 - ∫ s in Ici t.1,
      (s - t.1) * stiffness ε p s * extendFrom T B s, by
    have hA : ContinuousOn
        (fun u => ∫ s in Ici u, s * stiffness ε p s * extendFrom T B s)
        (Ici T) :=
      (continuousOn_integral_Ici
        ((continuous_id.mul (continuous_stiffness hp.le)).mul
          (continuous_extendFrom B))
        (integrableOn_mul_extendFrom hε hp B).1).mono
        (fun s hs => le_trans hT hs)
    have hC : ContinuousOn
        (fun u => ∫ s in Ici u, stiffness ε p s * extendFrom T B s)
        (Ici T) :=
      (continuousOn_integral_Ici
        ((continuous_stiffness hp.le).mul (continuous_extendFrom B))
        (integrableOn_mul_extendFrom hε hp B).2).mono
        (fun s hs => le_trans hT hs)
    have hg : ContinuousOn (fun u => 1
        - ((∫ s in Ici u, s * stiffness ε p s * extendFrom T B s)
          - u * ∫ s in Ici u, stiffness ε p s * extendFrom T B s))
        (Ici T) :=
      continuousOn_const.sub (hA.sub (continuousOn_id.mul hC))
    rw [continuousOn_iff_continuous_restrict] at hg
    refine hg.congr (fun t => ?_)
    simp only [Set.restrict_apply]
    congr 1
    have ht : 0 ≤ t.1 := le_trans hT t.2
    have h1 : IntegrableOn
        (fun s => s * stiffness ε p s * extendFrom T B s) (Ici t.1) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_mul_extendFrom hε hp B).1.mono_set
        (fun s hs => lt_of_le_of_lt ht hs)
    have h2 : IntegrableOn
        (fun s => t.1 * (stiffness ε p s * extendFrom T B s)) (Ici t.1) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((integrableOn_mul_extendFrom hε hp B).2.mono_set
        (fun s hs => lt_of_le_of_lt ht hs)).const_mul _
    rw [← smul_eq_mul (α := ℝ) (a := t.1)
      (a' := ∫ s in Ici t.1, stiffness ε p s * extendFrom T B s),
      ← MeasureTheory.integral_smul,
      ← integral_sub h1 (by simpa [smul_eq_mul] using h2)]
    refine setIntegral_congr_fun measurableSet_Ici (fun s _ => ?_)
    simp only [Pi.sub_apply, smul_eq_mul]
    ring⟩
    (2 * (1 + ‖B‖ * ktMoment (stiffness ε p) T)) (by
    intro t u
    have hbound : ∀ v : Ici T,
        ‖1 - ∫ s in Ici v.1, (s - v.1) * stiffness ε p s
          * extendFrom T B s‖
          ≤ 1 + ‖B‖ * ktMoment (stiffness ε p) T := by
      intro v
      have hv : 0 ≤ v.1 := le_trans hT v.2
      calc ‖1 - ∫ s in Ici v.1, (s - v.1) * stiffness ε p s
              * extendFrom T B s‖
          ≤ ‖(1 : ℝ)‖ + ‖∫ s in Ici v.1, (s - v.1) * stiffness ε p s
              * extendFrom T B s‖ := norm_sub_le _ _
        _ ≤ 1 + ‖B‖ * ktMoment (stiffness ε p) v.1 := by
            have h := norm_integral_ktMoment_mul_le hε hp hv
              (continuous_extendFrom B) (norm_extendFrom_le B)
            simp only [norm_one]
            linarith [h]
        _ ≤ 1 + ‖B‖ * ktMoment (stiffness ε p) T := by
            have h := ktMoment_le_of_le hε hp hT v.2
            have hB : 0 ≤ ‖B‖ := norm_nonneg _
            linarith [mul_le_mul_of_nonneg_left h hB]
    rw [Real.dist_eq]
    calc |(1 - ∫ s in Ici t.1, (s - t.1) * stiffness ε p s
            * extendFrom T B s)
          - (1 - ∫ s in Ici u.1, (s - u.1) * stiffness ε p s
            * extendFrom T B s)|
        ≤ ‖1 - ∫ s in Ici t.1, (s - t.1) * stiffness ε p s
            * extendFrom T B s‖
          + ‖1 - ∫ s in Ici u.1, (s - u.1) * stiffness ε p s
            * extendFrom T B s‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_sub_le _ _
      _ ≤ 2 * (1 + ‖B‖ * ktMoment (stiffness ε p) T) := by
          linarith [hbound t, hbound u])

theorem volterraOp_apply {ε p T : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hT : 0 ≤ T) (B : Ici T →ᵇ ℝ) (t : Ici T) :
    volterraOp hε hp hT B t
      = 1 - ∫ s in Ici t.1, (s - t.1) * stiffness ε p s
          * extendFrom T B s :=
  rfl

theorem contractingWith_volterraOp {ε p T : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hT : 0 ≤ T) (hM : ktMoment (stiffness ε p) T < 1) :
    ContractingWith ⟨ktMoment (stiffness ε p) T,
      ktMoment_nonneg hT⟩ (volterraOp hε hp hT) := by
  refine ⟨hM, LipschitzWith.of_dist_le_mul (fun B C => ?_)⟩
  simp only [NNReal.coe_mk]
  rw [BoundedContinuousFunction.dist_le
    (mul_nonneg (ktMoment_nonneg hT) dist_nonneg)]
  intro t
  have ht : 0 ≤ t.1 := le_trans hT t.2
  have hdiff : volterraOp hε hp hT B t - volterraOp hε hp hT C t
      = -∫ s in Ici t.1, (s - t.1) * stiffness ε p s
          * (extendFrom T B s - extendFrom T C s) := by
    rw [volterraOp_apply, volterraOp_apply]
    have h1 : IntegrableOn (fun s => (s - t.1) * stiffness ε p s
        * extendFrom T B s) (Ici t.1) := by
      refine ((integrableOn_ktMoment_integrand hε hp ht).const_mul
        ‖B‖).mono' ?_ ?_
      · exact (((continuous_id.sub continuous_const).mul
          (continuous_stiffness hp.le)).mul
          (continuous_extendFrom B)).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => ?_)
        have hs' : t.1 ≤ s := hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - t.1),
          abs_of_pos (stiffness_pos ε p s)]
        calc (s - t.1) * stiffness ε p s * |extendFrom T B s|
            ≤ (s - t.1) * stiffness ε p s * ‖B‖ :=
              mul_le_mul_of_nonneg_left
                (by have h := norm_extendFrom_le B s
                    rwa [Real.norm_eq_abs] at h)
                (mul_nonneg (by linarith) (stiffness_pos ε p s).le)
          _ = ‖B‖ * ((s - t.1) * stiffness ε p s) := by ring
    have h2 : IntegrableOn (fun s => (s - t.1) * stiffness ε p s
        * extendFrom T C s) (Ici t.1) := by
      refine ((integrableOn_ktMoment_integrand hε hp ht).const_mul
        ‖C‖).mono' ?_ ?_
      · exact (((continuous_id.sub continuous_const).mul
          (continuous_stiffness hp.le)).mul
          (continuous_extendFrom C)).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => ?_)
        have hs' : t.1 ≤ s := hs
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ s - t.1),
          abs_of_pos (stiffness_pos ε p s)]
        calc (s - t.1) * stiffness ε p s * |extendFrom T C s|
            ≤ (s - t.1) * stiffness ε p s * ‖C‖ :=
              mul_le_mul_of_nonneg_left
                (by have h := norm_extendFrom_le C s
                    rwa [Real.norm_eq_abs] at h)
                (mul_nonneg (by linarith) (stiffness_pos ε p s).le)
          _ = ‖C‖ * ((s - t.1) * stiffness ε p s) := by ring
    have hring : (1 - ∫ s in Ici t.1, (s - t.1) * stiffness ε p s
          * extendFrom T B s)
        - (1 - ∫ s in Ici t.1, (s - t.1) * stiffness ε p s
          * extendFrom T C s)
        = -((∫ s in Ici t.1, (s - t.1) * stiffness ε p s
          * extendFrom T B s)
          - ∫ s in Ici t.1, (s - t.1) * stiffness ε p s
          * extendFrom T C s) := by ring
    rw [hring, ← integral_sub h1 h2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici (fun s _ => ?_)
    ring
  rw [Real.dist_eq, ← Real.norm_eq_abs, hdiff, norm_neg]
  calc ‖∫ s in Ici t.1, (s - t.1) * stiffness ε p s
          * (extendFrom T B s - extendFrom T C s)‖
      ≤ dist B C * ktMoment (stiffness ε p) t.1 :=
        norm_integral_ktMoment_mul_le hε hp ht
          ((continuous_extendFrom B).sub (continuous_extendFrom C))
          (fun s => by
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact BoundedContinuousFunction.dist_coe_le_dist _)
    _ ≤ dist B C * ktMoment (stiffness ε p) T :=
        mul_le_mul_of_nonneg_left (ktMoment_le_of_le hε hp hT t.2)
          dist_nonneg
    _ = ktMoment (stiffness ε p) T * dist B C := by ring


/-- Tail integral split at a finite point. -/
theorem integral_Ici_eq_sub_intervalIntegral {f : ℝ → ℝ} {T u : ℝ}
    (hT : 0 ≤ T) (hTu : T ≤ u) (hint : IntegrableOn f (Ioi 0)) :
    ∫ s in Ici u, f s ∂volume
      = (∫ s in Ici T, f s ∂volume) - ∫ s in T..u, f s ∂volume := by
  have hsplit : ∫ s in Ioi T, f s ∂volume
      = ∫ s in Ioc T u, f s ∂volume + ∫ s in Ioi u, f s ∂volume := by
    have h := setIntegral_union (s := Ioc T u) (t := Ioi u)
      (Set.disjoint_left.mpr (fun s hs1 hs2 => by
        have h1 : s ≤ u := hs1.2
        have h2 : u < s := hs2
        linarith))
      measurableSet_Ioi
      (hint.mono_set (fun s hs => lt_of_le_of_lt hT hs.1))
      (hint.mono_set (fun s hs => lt_of_le_of_lt (le_trans hT hTu) hs))
    rwa [Ioc_union_Ioi_eq_Ioi hTu] at h
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
    intervalIntegral.integral_of_le hTu]
  linarith [hsplit]

/-- **Principal (bounded) solution exists on a tail.**
There are `T ≥ 0` and `B : ℝ → ℝ` (extended constantly below `T`)
with `B(t) → 1`, `B > 1/2` on `[T, ∞)`, satisfying the Volterra
equation `B(t) = 1 - ∫_t^∞ (s-t) q(s) B(s) ds` for `t ≥ T`, and
`B'(t) = ∫_t^∞ q(s) B(s) ds`, `B''(t) = -q(t) B(t)` for `t > T`.
Extension to a solution on all of `ℝ` (ODE existence/uniqueness) is
not formalised here. -/
theorem exists_principal_solution {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ T ≥ 0, ∃ B : ℝ → ℝ, Continuous B ∧ Tendsto B atTop (𝓝 1)
      ∧ (∀ t ≥ T, B t = 1 - ∫ s in Ici t, (s - t) * stiffness ε p s * B s)
      ∧ (∀ t ≥ T, 1 / 2 < B t)
      ∧ (∀ t > T, HasDerivAt B
          (∫ s in Ici t, stiffness ε p s * B s) t)
      ∧ (∀ t > T, HasDerivAt (deriv B)
          (-(stiffness ε p t * B t)) t) := by
  have hev := (tendsto_ktMoment_atTop hε hp).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))
  rw [eventually_atTop] at hev
  obtain ⟨T0, hT0⟩ := hev
  set T : ℝ := max T0 0 with hTdef
  have hT : 0 ≤ T := le_max_right _ _
  have hM : ktMoment (stiffness ε p) T < 1 / 3 :=
    hT0 T (le_max_left _ _)
  have hM1 : ktMoment (stiffness ε p) T < 1 := by linarith
  set B₀ : Ici T →ᵇ ℝ :=
    ContractingWith.fixedPoint (volterraOp hε hp hT)
      (contractingWith_volterraOp hε hp hT hM1) with hB₀def
  have hfix : volterraOp hε hp hT B₀ = B₀ :=
    (contractingWith_volterraOp hε hp hT hM1).fixedPoint_isFixedPt.eq
  set B : ℝ → ℝ := extendFrom T B₀ with hBdef
  have heq : ∀ t ≥ T, B t
      = 1 - ∫ s in Ici t, (s - t) * stiffness ε p s * B s := by
    intro t ht
    have h1 : B₀ ⟨t, ht⟩ = volterraOp hε hp hT B₀ ⟨t, ht⟩ := by
      rw [hfix]
    rw [hBdef, extendFrom_of_ge B₀ ht, h1, volterraOp_apply]
  have hbound : ∀ t ≥ T, ‖B t - 1‖ ≤ ‖B₀‖ * ktMoment (stiffness ε p) t := by
    intro t ht
    rw [heq t ht]
    have h : (1 - ∫ s in Ici t, (s - t) * stiffness ε p s * B s) - 1
        = -∫ s in Ici t, (s - t) * stiffness ε p s * B s := by ring
    rw [h, norm_neg]
    exact norm_integral_ktMoment_mul_le hε hp (le_trans hT ht)
      (continuous_extendFrom B₀) (norm_extendFrom_le B₀)
  have hnorm : ‖B₀‖ ≤ 3 / 2 := by
    have hle : ‖B₀‖ ≤ 1 + ‖B₀‖ * ktMoment (stiffness ε p) T := by
      rw [BoundedContinuousFunction.norm_le
        (add_nonneg zero_le_one
          (mul_nonneg (norm_nonneg _) (ktMoment_nonneg hT)))]
      intro t
      have ht : T ≤ t.1 := t.2
      have hBt : B₀ t = B t.1 := by
        rw [hBdef, extendFrom_of_ge B₀ ht]
      rw [hBt]
      calc ‖B t.1‖ ≤ ‖B t.1 - 1‖ + ‖(1 : ℝ)‖ := by
            conv_lhs => rw [show B t.1 = (B t.1 - 1) + 1 from by ring]
            exact norm_add_le _ _
        _ ≤ ‖B₀‖ * ktMoment (stiffness ε p) T + 1 := by
            have h1 := hbound t.1 ht
            have h2 : ‖B₀‖ * ktMoment (stiffness ε p) t.1
                ≤ ‖B₀‖ * ktMoment (stiffness ε p) T :=
              mul_le_mul_of_nonneg_left
                (ktMoment_le_of_le hε hp hT ht) (norm_nonneg _)
            simp only [norm_one]
            linarith
        _ = 1 + ‖B₀‖ * ktMoment (stiffness ε p) T := by ring
    have hMnn : 0 ≤ ktMoment (stiffness ε p) T := ktMoment_nonneg hT
    nlinarith [norm_nonneg B₀, hle, hM, hMnn]
  have hB' : ∀ t > T, HasDerivAt B
      (∫ s in Ici t, stiffness ε p s * B s) t := by
    intro t ht
    have hcontB : Continuous B := continuous_extendFrom B₀
    have hAint := (integrableOn_mul_extendFrom hε hp B₀).1
    have hCint := (integrableOn_mul_extendFrom hε hp B₀).2
    have hAcont : Continuous fun s => s * stiffness ε p s * B s :=
      (continuous_id.mul (continuous_stiffness hp.le)).mul hcontB
    have hCcont : Continuous fun s => stiffness ε p s * B s :=
      (continuous_stiffness hp.le).mul hcontB
    -- B =ᶠ[𝓝 t] fun u => 1 - ((A T - ∫_T..u) - u * (C T - ∫_T..u))
    have hev_eq : B =ᶠ[𝓝 t] fun u => 1
        - (((∫ s in Ici T, s * stiffness ε p s * B s)
            - ∫ s in T..u, s * stiffness ε p s * B s)
          - u * ((∫ s in Ici T, stiffness ε p s * B s)
            - ∫ s in T..u, stiffness ε p s * B s)) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      have huT : T ≤ u := hu.le
      rw [heq u huT]
      congr 1
      have h1 : IntegrableOn (fun s => s * stiffness ε p s * B s)
          (Ici u) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact hAint.mono_set (fun s hs =>
          lt_of_le_of_lt (le_trans hT huT) hs)
      have h2 : IntegrableOn (fun s => u * (stiffness ε p s * B s))
          (Ici u) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (hCint.mono_set (fun s hs =>
          lt_of_le_of_lt (le_trans hT huT) hs)).const_mul _
      have hAeq := integral_Ici_eq_sub_intervalIntegral hT huT hAint
      have hCeq := integral_Ici_eq_sub_intervalIntegral hT huT hCint
      rw [← hAeq, ← hCeq, ← smul_eq_mul (α := ℝ) (a := u)
        (a' := ∫ s in Ici u, stiffness ε p s * B s),
        ← MeasureTheory.integral_smul,
        ← integral_sub h1 (by simpa [smul_eq_mul] using h2)]
      refine setIntegral_congr_fun measurableSet_Ici (fun s _ => ?_)
      simp only [Pi.sub_apply, smul_eq_mul]
      ring
    have hderivA : HasDerivAt
        (fun u => (∫ s in Ici T, s * stiffness ε p s * B s)
          - ∫ s in T..u, s * stiffness ε p s * B s)
        (-(t * stiffness ε p t * B t)) t :=
      (intervalIntegral.integral_hasDerivAt_right
        (hAcont.intervalIntegrable T t)
        (hAcont.stronglyMeasurableAtFilter volume (𝓝 t))
        hAcont.continuousAt).const_sub _
    have hderivC : HasDerivAt
        (fun u => (∫ s in Ici T, stiffness ε p s * B s)
          - ∫ s in T..u, stiffness ε p s * B s)
        (-(stiffness ε p t * B t)) t :=
      (intervalIntegral.integral_hasDerivAt_right
        (hCcont.intervalIntegrable T t)
        (hCcont.stronglyMeasurableAtFilter volume (𝓝 t))
        hCcont.continuousAt).const_sub _
    have hderiv : HasDerivAt (fun u => 1
        - (((∫ s in Ici T, s * stiffness ε p s * B s)
            - ∫ s in T..u, s * stiffness ε p s * B s)
          - u * ((∫ s in Ici T, stiffness ε p s * B s)
            - ∫ s in T..u, stiffness ε p s * B s)))
        (∫ s in Ici t, stiffness ε p s * B s) t := by
      have h := (hderivA.sub ((hasDerivAt_id t).mul hderivC)).const_sub 1
      refine h.congr_deriv ?_
      rw [integral_Ici_eq_sub_intervalIntegral hT ht.le hCint]
      simp only [id_eq]
      ring
    exact hderiv.congr_of_eventuallyEq hev_eq
  refine ⟨T, hT, B, continuous_extendFrom B₀, ?_, heq, ?_, ?_, ?_⟩
  · -- B → 1
    have hlim : Tendsto (fun t => ‖B₀‖ * ktMoment (stiffness ε p) t)
        atTop (𝓝 0) := by
      simpa using (tendsto_ktMoment_atTop hε hp).const_mul ‖B₀‖
    have h := squeeze_zero_norm' (f := fun t => B t - 1)
      (by filter_upwards [eventually_ge_atTop T] with t ht
          exact hbound t ht) hlim
    have h2 : Tendsto (fun t => (B t - 1) + 1) atTop (𝓝 (0 + 1)) :=
      h.add tendsto_const_nhds
    simpa using h2
  · -- B > 1/2 on [T, ∞)
    intro t ht
    have h1 := hbound t ht
    have h2 : ‖B₀‖ * ktMoment (stiffness ε p) t
        ≤ (3 / 2) * ktMoment (stiffness ε p) T :=
      mul_le_mul hnorm (ktMoment_le_of_le hε hp hT ht)
        (ktMoment_nonneg (le_trans hT ht)) (by norm_num)
    rw [Real.norm_eq_abs] at h1
    have h3 : |B t - 1| < 1 / 2 := lt_of_le_of_lt (le_trans h1 h2) (by
      linarith [hM])
    have h4 := (abs_lt.mp h3).1
    linarith
  · intro t ht
    exact hB' t ht
  · -- second derivative: deriv B = C near t, C' = -q B
    intro t ht
    have hcontB : Continuous B := continuous_extendFrom B₀
    have hCint := (integrableOn_mul_extendFrom hε hp B₀).2
    have hCcont : Continuous fun s => stiffness ε p s * B s :=
      (continuous_stiffness hp.le).mul hcontB
    -- deriv B equals the tail integral C on (T, ∞), by the previous part
    have hderiv_eq : deriv B =ᶠ[𝓝 t]
        fun u => ∫ s in Ici u, stiffness ε p s * B s := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      -- apply the derivative formula proved above at u
      exact (hB' u hu).deriv
    have hderivC : HasDerivAt
        (fun u => ∫ s in Ici u, stiffness ε p s * B s)
        (-(stiffness ε p t * B t)) t := by
      have hev_eq : (fun u => ∫ s in Ici u, stiffness ε p s * B s)
          =ᶠ[𝓝 t] fun u => (∫ s in Ici T, stiffness ε p s * B s)
            - ∫ s in T..u, stiffness ε p s * B s := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        exact integral_Ici_eq_sub_intervalIntegral hT hu.le hCint
      have h := (intervalIntegral.integral_hasDerivAt_right
        (hCcont.intervalIntegrable T t)
        (hCcont.stronglyMeasurableAtFilter volume (𝓝 t))
        hCcont.continuousAt).const_sub
        (∫ s in Ici T, stiffness ε p s * B s)
      exact h.congr_of_eventuallyEq hev_eq
    exact hderivC.congr_of_eventuallyEq hderiv_eq


end AgingSpring
