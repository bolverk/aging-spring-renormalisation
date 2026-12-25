import AgingSpring.Basic

open MeasureTheory Set intervalIntegral Filter Topology

namespace AgingSpring

theorem continuous_stiffness {ε p : ℝ} (hp : 0 ≤ p) :
    Continuous (stiffness ε p) := by
  unfold stiffness
  apply Real.continuous_exp.comp
  apply continuous_const.mul
  exact continuous_abs.rpow_const (fun _ => Or.inr hp)

theorem stiffness_le {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) (n : ℕ)
    {s : ℝ} (hs : 1 ≤ s) :
    stiffness ε p s ≤ (Nat.factorial n : ℝ) / ε ^ n * s ^ (-(n * p)) := by
  have hs0 : 0 < s := by linarith
  have hy : 0 ≤ ε * s ^ p :=
    mul_nonneg hε.le (Real.rpow_nonneg hs0.le p)
  have hterm : (ε * s ^ p) ^ n / Nat.factorial n ≤ Real.exp (ε * s ^ p) := by
    have hsum := NormedSpace.expSeries_div_hasSum_exp ℝ (ε * s ^ p)
    rw [← Real.exp_eq_exp_ℝ] at hsum
    rw [← hsum.tsum_eq]
    refine le_trans ?_ (sum_le_tsum {n} (fun i _ => by positivity)
      (Real.summable_pow_div_factorial _))
    simp
  have hpos : 0 < (ε * s ^ p) ^ n / Nat.factorial n := by positivity
  have hstiff : stiffness ε p s = (Real.exp (ε * s ^ p))⁻¹ := by
    rw [stiffness_of_nonneg hs0.le, show -ε * s ^ p = -(ε * s ^ p) by ring, Real.exp_neg]
  rw [hstiff]
  have hinv : (Real.exp (ε * s ^ p))⁻¹ ≤ ((ε * s ^ p) ^ n / Nat.factorial n)⁻¹ :=
    inv_anti₀ hpos hterm
  refine le_trans hinv ?_
  rw [inv_div, mul_pow]
  have hpow : (s ^ p) ^ n = s ^ (n * p) := by
    rw [← Real.rpow_natCast (s ^ p) n, ← Real.rpow_mul hs0.le]
    ring_nf
  rw [hpow]
  rw [Real.rpow_neg hs0.le]
  field_simp

/-- `s^k e^{-ε s^p}` is integrable at infinity, for every real `k`. -/
theorem integrableOn_Ioi_one_rpow_mul_stiffness {ε p k : ℝ}
    (hε : 0 < ε) (hp : 0 < p) (hk : 0 ≤ k) :
    IntegrableOn (fun s => s ^ k * stiffness ε p s) (Ioi 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((k + 2) / p)
  have hnp : k + 2 < n * p := by
    have := (div_lt_iff₀ hp).mp hn
    linarith [this]
  set C : ℝ := (Nat.factorial n : ℝ) / ε ^ n with hC
  have hCnn : 0 ≤ C := by positivity
  have hbound : ∀ s ∈ Ioi (1 : ℝ),
      ‖s ^ k * stiffness ε p s‖ ≤ C * s ^ (-2 : ℝ) := by
    intro s hs
    have hs1 : 1 ≤ s := hs.le
    have hs0 : 0 < s := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs0.le k),
      abs_of_pos (stiffness_pos ε p s)]
    calc s ^ k * stiffness ε p s
        ≤ s ^ k * (C * s ^ (-(n * p))) :=
          mul_le_mul_of_nonneg_left (stiffness_le hε hp n hs1)
            (Real.rpow_nonneg hs0.le k)
      _ = C * s ^ (k - n * p) := by
          have hpow : s ^ k * s ^ (-(n * p)) = s ^ (k - n * p) := by
            rw [← Real.rpow_add hs0, sub_eq_add_neg]
          calc s ^ k * (C * s ^ (-(n * p))) = C * (s ^ k * s ^ (-(n * p))) := by ring
            _ = C * s ^ (k - n * p) := by rw [hpow]
      _ ≤ C * s ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)) hCnn
  have hcont : Continuous (fun s => s ^ k * stiffness ε p s) :=
    (continuous_id.rpow_const (fun _ => Or.inr hk)).mul
      (continuous_stiffness hp.le)
  exact ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num)
    one_pos).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi hbound)

theorem integrableOn_Ioi_zero_rpow_mul_stiffness {ε p k : ℝ}
    (hε : 0 < ε) (hp : 0 < p) (hk : 0 ≤ k) :
    IntegrableOn (fun s => s ^ k * stiffness ε p s) (Ioi 0) := by
  have hcont : Continuous (fun s => s ^ k * stiffness ε p s) :=
    (continuous_id.rpow_const (fun _ => Or.inr hk)).mul
      (continuous_stiffness hp.le)
  have hsplit : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 :=
    Ioc_union_Ioi_eq_Ioi (by norm_num)
  rw [← hsplit, integrableOn_union]
  constructor
  · exact (hcont.continuousOn.integrableOn_Icc).mono_set
      (fun s hs => ⟨hs.1.le, hs.2⟩)
  · exact integrableOn_Ioi_one_rpow_mul_stiffness hε hp hk

theorem integrableOn_stiffness {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    IntegrableOn (stiffness ε p) (Ioi 0) := by
  have h := integrableOn_Ioi_zero_rpow_mul_stiffness hε hp (k := 0) le_rfl
  simpa using h

theorem integrableOn_id_mul_stiffness {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    IntegrableOn (fun s => s * stiffness ε p s) (Ioi 0) := by
  have h := integrableOn_Ioi_zero_rpow_mul_stiffness hε hp (k := 1) zero_le_one
  simpa using h

theorem integrableOn_ktMoment_integrand {ε p T : ℝ}
    (hε : 0 < ε) (hp : 0 < p) (hT : 0 ≤ T) :
    IntegrableOn (fun s => (s - T) * stiffness ε p s) (Ici T) := by
  have h1 : IntegrableOn (fun s => s * stiffness ε p s) (Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_id_mul_stiffness hε hp).mono_set
      (fun s hs => lt_of_le_of_lt hT hs)
  have h2 : IntegrableOn (fun s => T * stiffness ε p s) (Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((integrableOn_stiffness hε hp).mono_set
      (fun s hs => lt_of_le_of_lt hT hs)).const_mul T
  have h := h1.sub h2
  refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ici
  simp [Pi.sub_apply]
  ring

/-- There is a time after which the Krisner–Troy criterion applies:
the tail moment `∫_T^∞ (s-T) e^{-ε s^p} ds` is eventually `< 1`. -/
theorem exists_ktMoment_stiffness_lt_one {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ T ≥ 0, ktMoment (stiffness ε p) T < 1 := by
  have htail : Tendsto (fun n : ℕ => ∫ s in Ici (n : ℝ), s * stiffness ε p s)
      atTop (𝓝 0) := by
    have L := tendsto_setIntegral_of_antitone (μ := volume)
      (f := fun s => s * stiffness ε p s)
      (s := fun n : ℕ => Ici (n : ℝ))
      (fun _ => measurableSet_Ici)
      (fun m n hmn => Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn))
      ⟨1, (integrableOn_id_mul_stiffness hε hp).mono_set
        (fun s hs => by
          have hs' : (1 : ℝ) ≤ s := by simpa using hs
          simp only [mem_Ioi]
          linarith)⟩
    have hInter : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro x hx
      simp only [mem_iInter, mem_Ici, not_forall, not_le] at hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact absurd (hx n) (not_le.mpr hn)
    simpa [hInter] using L
  have hev := htail.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rw [eventually_atTop] at hev
  obtain ⟨n, hn⟩ := hev
  refine ⟨((n + 1 : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
  refine lt_of_le_of_lt ?_ (hn (n + 1) (Nat.le_succ n))
  apply setIntegral_mono_on
    (integrableOn_ktMoment_integrand hε hp (Nat.cast_nonneg _))
    ((integrableOn_id_mul_stiffness hε hp).mono_set
      (fun s hs => by
        have hs' : ((n + 1 : ℕ) : ℝ) ≤ s := hs
        simp only [mem_Ioi]
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        linarith))
    measurableSet_Ici
  intro s hs
  have hs' : ((n + 1 : ℕ) : ℝ) ≤ s := hs
  exact mul_le_mul_of_nonneg_right (by linarith) (stiffness_pos ε p s).le

/-- **Finite oscillation of the aging spring.**
For `ε, p > 0` there is `T ≥ 0` such that no solution of
`x'' + e^{-ε t^p} x = 0` has two zeros after `T` with a nonzero value
between them. -/
theorem aging_spring_finite_oscillation {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {x : ℝ → ℝ} (hx : IsSolution (stiffness ε p) x) :
    ∃ T ≥ 0, ∀ a b, T ≤ a → a < b → x a = 0 → x b = 0 →
      ∀ t ∈ Icc a b, x t = 0 := by
  obtain ⟨T, hT0, hT⟩ := exists_ktMoment_stiffness_lt_one hε hp
  refine ⟨T, hT0, fun a b ha hab hxa hxb =>
    eq_zero_on_Icc_of_ktMoment_lt_one (continuous_stiffness hp.le) hx
      (fun s _ => (stiffness_pos ε p s).le)
      (integrableOn_ktMoment_integrand hε hp hT0) hT ha hab hxa hxb⟩

end AgingSpring
