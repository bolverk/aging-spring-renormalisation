import AgingSpring.Monotonicity

open MeasureTheory Set Filter Topology

namespace AgingSpring

/-- Tail integral of an integrable continuous function is continuous
in the lower limit (on `[0, ∞)`). -/
theorem continuousOn_integral_Ici {f : ℝ → ℝ} (hf : Continuous f)
    (hint : IntegrableOn f (Ioi 0)) :
    ContinuousOn (fun T => ∫ s in Ici T, f s ∂volume) (Ici 0) := by
  have heq : ∀ T ∈ Ici (0 : ℝ),
      (∫ s in Ici T, f s ∂volume)
        = (∫ s in Ici 0, f s ∂volume) - ∫ s in (0 : ℝ)..T, f s ∂volume := by
    intro T hT
    have hT0 : 0 ≤ T := hT
    have hsplit : ∫ s in Ioi 0, f s ∂volume
        = ∫ s in Ioc 0 T, f s ∂volume + ∫ s in Ioi T, f s ∂volume := by
      have h := setIntegral_union (s := Ioc (0 : ℝ) T) (t := Ioi T)
        (Set.disjoint_left.mpr (fun s hs1 hs2 => by
          have h1 : s ≤ T := hs1.2
          have h2 : T < s := hs2
          linarith))
        measurableSet_Ioi
        (hint.mono_set (fun s hs => hs.1))
        (hint.mono_set (fun s hs => lt_of_le_of_lt hT0 hs))
      rwa [Ioc_union_Ioi_eq_Ioi hT0] at h
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
      intervalIntegral.integral_of_le hT0]
    linarith [hsplit]
  refine ContinuousOn.congr ?_ heq
  exact continuousOn_const.sub
    (intervalIntegral.continuous_primitive
      (fun a b => hf.intervalIntegrable a b) 0).continuousOn

/-- The Krisner–Troy moment as a difference of tail integrals. -/
theorem ktMoment_eq {ε p T : ℝ} (hε : 0 < ε) (hp : 0 < p) (hT : 0 ≤ T) :
    ktMoment (stiffness ε p) T
      = (∫ s in Ici T, s * stiffness ε p s ∂volume)
        - T * ∫ s in Ici T, stiffness ε p s ∂volume := by
  have h1 : IntegrableOn (fun s => s * stiffness ε p s) (Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_id_mul_stiffness hε hp).mono_set
      (fun s hs => lt_of_le_of_lt hT hs)
  have h2 : IntegrableOn (fun s => T * stiffness ε p s) (Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((integrableOn_stiffness hε hp).mono_set
      (fun s hs => lt_of_le_of_lt hT hs)).const_mul T
  rw [ktMoment, ← smul_eq_mul (α := ℝ) (a := T)
    (a' := ∫ s in Ici T, stiffness ε p s ∂volume),
    ← MeasureTheory.integral_smul,
    ← integral_sub h1 (by simpa [smul_eq_mul] using h2)]
  refine setIntegral_congr_fun measurableSet_Ici (fun s _ => ?_)
  simp only [Pi.sub_apply, smul_eq_mul]
  ring

theorem continuousOn_ktMoment {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ContinuousOn (ktMoment (stiffness ε p)) (Ici 0) := by
  refine ContinuousOn.congr ?_ (fun T hT => ktMoment_eq hε hp hT)
  exact (continuousOn_integral_Ici
    (continuous_id.mul (continuous_stiffness hp.le))
    (integrableOn_id_mul_stiffness hε hp)).sub
    (continuousOn_id.mul (continuousOn_integral_Ici
      (continuous_stiffness hp.le) (integrableOn_stiffness hε hp)))

theorem ktMoment_nonneg {ε p T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ktMoment (stiffness ε p) T := by
  refine setIntegral_nonneg measurableSet_Ici (fun s hs =>
    mul_nonneg (by have hs' : T ≤ s := hs; linarith)
      (stiffness_pos ε p s).le)

theorem ktMoment_le_tail {ε p T : ℝ} (hε : 0 < ε) (hp : 0 < p) (hT : 0 ≤ T) :
    ktMoment (stiffness ε p) T ≤ ∫ s in Ici T, s * stiffness ε p s := by
  refine setIntegral_mono_on (integrableOn_ktMoment_integrand hε hp hT) ?_
    measurableSet_Ici (fun s hs => ?_)
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_id_mul_stiffness hε hp).mono_set
      (fun s hs => lt_of_le_of_lt hT hs)
  · have hs' : T ≤ s := hs
    exact mul_le_mul_of_nonneg_right (by linarith) (stiffness_pos ε p s).le

theorem tendsto_ktMoment_atTop {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    Tendsto (ktMoment (stiffness ε p)) atTop (𝓝 0) := by
  have htail := tendsto_integral_Ici_nat (integrableOn_id_mul_stiffness hε hp)
  rw [Metric.tendsto_atTop] at htail ⊢
  intro ε' hε'
  obtain ⟨n, hn⟩ := htail ε' hε'
  refine ⟨(n : ℝ), fun T hT => ?_⟩
  have hT0 : 0 ≤ T := le_trans (Nat.cast_nonneg n) hT
  have hle : ∫ s in Ici T, s * stiffness ε p s
      ≤ ∫ s in Ici (n : ℝ), s * stiffness ε p s := by
    refine setIntegral_mono_set ?_ ?_ ?_
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_id_mul_stiffness hε hp).mono_set
        (fun s hs => show 0 < s from lt_of_le_of_lt (Nat.cast_nonneg n) hs)
    · refine ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => ?_)
      have hs' : (n : ℝ) ≤ s := hs
      exact mul_nonneg (le_trans (Nat.cast_nonneg n) hs')
        (stiffness_pos ε p s).le
    · exact ae_of_all volume (fun s hs => le_trans hT hs)
  have hdist := hn n le_rfl
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  rw [abs_of_nonneg (ktMoment_nonneg hT0)]
  refine lt_of_le_of_lt (le_trans (ktMoment_le_tail hε hp hT0) hle) ?_
  rwa [abs_of_nonneg] at hdist
  refine setIntegral_nonneg measurableSet_Ici (fun s hs => ?_)
  have hs' : (n : ℝ) ≤ s := hs
  exact mul_nonneg (le_trans (Nat.cast_nonneg n) hs') (stiffness_pos ε p s).le

theorem integral_Ici_stiffness_pos {ε p T : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    0 < ∫ s in Ici T, stiffness ε p s := by
  have hpos : 0 < ∫ s in Icc (T + 1) (T + 2), stiffness ε p s := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : T + 1 ≤ T + 2)]
    refine intervalIntegral.integral_pos (by linarith)
      (continuous_stiffness hp.le).continuousOn
      (fun s _ => (stiffness_pos ε p s).le)
      ⟨T + 1, by constructor <;> linarith, stiffness_pos ε p _⟩
  refine lt_of_lt_of_le hpos ?_
  refine setIntegral_mono_set ?_ ?_ ?_
  · by_cases hT : 0 ≤ T
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_stiffness hε hp).mono_set
        (fun s hs => show 0 < s from lt_of_le_of_lt hT hs)
    · have hsplit : Ici T = Icc T 0 ∪ Ici 0 := by
        ext s
        simp only [mem_Ici, mem_union, mem_Icc]
        constructor
        · intro hs
          rcases le_or_lt s 0 with h | h
          · exact Or.inl ⟨hs, h⟩
          · exact Or.inr h.le
        · rintro (⟨hs, -⟩ | hs)
          · exact hs
          · linarith
      rw [hsplit, integrableOn_union]
      constructor
      · exact (continuous_stiffness hp.le).continuousOn.integrableOn_Icc
      · rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact integrableOn_stiffness hε hp
  · refine ae_restrict_of_forall_mem measurableSet_Ici (fun s _ =>
      (stiffness_pos ε p s).le)
  · exact ae_of_all volume (fun s hs => show T ≤ s by linarith [hs.1])

theorem strictAntiOn_ktMoment {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    StrictAntiOn (ktMoment (stiffness ε p)) (Ici 0) := by
  intro T1 hT1 T2 hT2 hlt
  have hT1' : 0 ≤ T1 := hT1
  have hT2' : 0 ≤ T2 := hT2
  have hsplit : ktMoment (stiffness ε p) T1
      = (∫ s in Ico T1 T2, (s - T1) * stiffness ε p s)
        + ∫ s in Ici T2, (s - T1) * stiffness ε p s := by
    have h := setIntegral_union (s := Ico T1 T2) (t := Ici T2)
      (Set.disjoint_left.mpr (fun s hs1 hs2 => by
        have h1 : s < T2 := hs1.2
        have h2 : T2 ≤ s := hs2
        linarith))
      measurableSet_Ici
      ((integrableOn_ktMoment_integrand hε hp hT1').mono_set
        (fun s hs => hs.1))
      ((integrableOn_ktMoment_integrand hε hp hT1').mono_set
        (fun s hs => le_trans hlt.le hs))
    rwa [Ico_union_Ici_eq_Ici hlt.le] at h
  have hnonneg : 0 ≤ ∫ s in Ico T1 T2, (s - T1) * stiffness ε p s := by
    refine setIntegral_nonneg measurableSet_Ico (fun s hs =>
      mul_nonneg (by linarith [hs.1]) (stiffness_pos ε p s).le)
  have htail : ∫ s in Ici T2, (s - T1) * stiffness ε p s ∂volume
      = ktMoment (stiffness ε p) T2
        + (T2 - T1) * ∫ s in Ici T2, stiffness ε p s ∂volume := by
    have h1 := integrableOn_ktMoment_integrand hε hp hT2'
    have h2 : IntegrableOn (fun s => (T2 - T1) * stiffness ε p s)
        (Ici T2) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((integrableOn_stiffness hε hp).mono_set
        (fun s hs => lt_of_le_of_lt hT2' hs)).const_mul _
    rw [ktMoment, ← smul_eq_mul (α := ℝ) (a := T2 - T1)
      (a' := ∫ s in Ici T2, stiffness ε p s ∂volume),
      ← MeasureTheory.integral_smul,
      ← integral_add h1 (by simpa [smul_eq_mul] using h2)]
    refine setIntegral_congr_fun measurableSet_Ici (fun s _ => ?_)
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  have hpos : 0 < (T2 - T1) * ∫ s in Ici T2, stiffness ε p s :=
    mul_pos (by linarith) (integral_Ici_stiffness_pos hε hp)
  rw [hsplit, htail]
  linarith

/-- **Exact Krisner–Troy threshold.** Either the moment is already
`< 1` at `T = 0`, or there is a unique `T* ≥ 0` with `M(T*) = 1`
(uniqueness from strict decrease). -/
theorem exists_ktMoment_eq_one_or_lt_one {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    (∃ T ≥ 0, ktMoment (stiffness ε p) T = 1)
      ∨ ktMoment (stiffness ε p) 0 < 1 := by
  by_cases h : ktMoment (stiffness ε p) 0 < 1
  · exact Or.inr h
  · left
    obtain ⟨T, hT0, hT⟩ := exists_ktMoment_stiffness_lt_one hε hp
    have hcont : ContinuousOn (ktMoment (stiffness ε p)) (Icc 0 T) :=
      (continuousOn_ktMoment hε hp).mono (fun s hs => hs.1)
    have hmem : (1 : ℝ) ∈ Icc (ktMoment (stiffness ε p) T)
        (ktMoment (stiffness ε p) 0) :=
      ⟨hT.le, le_of_not_lt h⟩
    obtain ⟨Tstar, hTstar, hval⟩ :=
      intermediate_value_Icc' hT0 hcont hmem
    exact ⟨Tstar, hTstar.1, hval⟩


end AgingSpring
