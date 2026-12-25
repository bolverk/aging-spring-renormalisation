import AgingSpring.PhaseBudget

open MeasureTheory Set intervalIntegral Filter Topology

namespace AgingSpring

/-- Forward Taylor expansion with integral remainder. -/
theorem taylor_forward {q x : ℝ → ℝ} (hq : Continuous q) (hx : IsSolution q x)
    (a c : ℝ) :
    x c = x a + (c - a) * deriv x a
      - ∫ s in a..c, (c - s) * (q s * x s) := by
  have hF : ∀ s, HasDerivAt (fun s => x s + (c - s) * deriv x s)
      ((s - c) * (q s * x s)) s := by
    intro s
    have h1 : HasDerivAt x (deriv x s) s := (hx.1 s).hasDerivAt
    have h2 : HasDerivAt (fun s => c - s) (-1) s := by
      simpa using (hasDerivAt_const s c).sub (hasDerivAt_id s)
    have h3 := h1.add (h2.mul (hx.2 s))
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun s => (s - c) * (q s * x s)) volume a c :=
    ((continuous_id.sub continuous_const).mul (hq.mul hx.1.continuous)).intervalIntegrable a c
  have h := integral_eq_sub_of_hasDerivAt (f := fun s => x s + (c - s) * deriv x s)
    (f' := fun s => (s - c) * (q s * x s)) (fun s _ => hF s) hint
  simp only [] at h
  have hcong : ∫ s in a..c, (c - s) * (q s * x s)
      = -∫ s in a..c, (s - c) * (q s * x s) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [hcong]
  linarith [h]

/-- Tail integral of an integrable function over `Ici n` tends to zero. -/
theorem tendsto_integral_Ici_nat {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫ s in Ici (n : ℝ), f s) atTop (𝓝 0) := by
  have L := tendsto_setIntegral_of_antitone (μ := volume) (f := f)
    (s := fun n : ℕ => Ici (n : ℝ))
    (fun _ => measurableSet_Ici)
    (fun m n hmn => Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn))
    ⟨1, hf.mono_set (fun s hs => by
      have hs' : (1 : ℝ) ≤ s := by simpa using hs
      simp only [mem_Ioi]
      linarith)⟩
  have hInter : ⋂ n : ℕ, Ici (n : ℝ) = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro x hx
    simp only [mem_iInter, mem_Ici] at hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact absurd (hx n) (not_le.mpr hn)
  simpa [hInter] using L

/-- Solutions grow at most linearly: `|x t| ≤ C (1 + t)` for `t ≥ T`. -/
theorem exists_linear_bound {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {x : ℝ → ℝ} (hx : IsSolution (stiffness ε p) x) :
    ∃ T ≥ 1, ∃ C ≥ 0, ∀ t ≥ T, |x t| ≤ C * (1 + t - T) := by
  -- choose T = n+1 with ∫_{Ici T} (1+s) q(s) ds < 1/2
  have hInt : IntegrableOn (fun s => (1 + s) * stiffness ε p s) (Ioi 0) := by
    have h0 := integrableOn_stiffness hε hp
    have h1 := integrableOn_id_mul_stiffness hε hp
    refine IntegrableOn.congr_fun (h0.add h1) (fun s _ => ?_) measurableSet_Ioi
    simp [Pi.add_apply]
    ring
  have htail := tendsto_integral_Ici_nat hInt
  have hev := htail.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  rw [eventually_atTop] at hev
  obtain ⟨n, hn⟩ := hev
  set T : ℝ := ((n + 1 : ℕ) : ℝ) with hTdef
  have hT1 : 1 ≤ T := by
    rw [hTdef]
    exact_mod_cast Nat.le_add_left 1 n
  have hsmall : ∫ s in Ici T, (1 + (s - T)) * stiffness ε p s < 1 / 2 := by
    refine lt_of_le_of_lt ?_ (hn (n + 1) (Nat.le_succ n))
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ici ?_
    · -- integrable (1+(s-T)) q on Ici T
      have h0 : IntegrableOn (stiffness ε p) (Ici T) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_stiffness hε hp).mono_set
          (fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith [hs, hT1])
      have h1 : IntegrableOn (fun s => (s - T) * stiffness ε p s) (Ici T) :=
        integrableOn_ktMoment_integrand hε hp (by linarith)
      refine IntegrableOn.congr_fun (h0.add h1) (fun s _ => ?_) measurableSet_Ici
      simp [Pi.add_apply]
      ring
    · exact hInt.mono_set (fun s hs => by
        have hs' : T ≤ s := hs
        simp only [mem_Ioi]
        linarith)
    · intro s hs
      have hs' : T ≤ s := hs
      apply mul_le_mul_of_nonneg_right _ (stiffness_pos ε p s).le
      linarith
  refine ⟨T, hT1, 2 * (|x T| + |deriv x T|), by positivity, ?_⟩
  intro t ht
  -- maximise φ(u) = |x u| / (1 + u - T) on [T, t]
  set φ : ℝ → ℝ := fun u => |x u| / (1 + u - T) with hφ
  have hφcont : ContinuousOn φ (Icc T t) := by
    apply ContinuousOn.div hx.1.continuous.abs.continuousOn
    · fun_prop
    · intro u hu
      have hu' : T ≤ u := hu.1
      linarith
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr ht) hφcont
  have hmax' : ∀ u ∈ Icc T t, φ u ≤ φ c := fun u hu => hmax hu
  have hcT : T ≤ c := hc.1
  have hden : 0 < 1 + c - T := by linarith
  have hφcnn : 0 ≤ φ c := by
    rw [hφ]
    positivity
  -- estimate at c via forward Taylor
  have htay := taylor_forward (continuous_stiffness hp.le) hx T c
  have hIntBound : |∫ s in T..c, (c - s) * (stiffness ε p s * x s)|
      ≤ φ c * (1 + c - T) * (1 / 2) := by
    calc |∫ s in T..c, (c - s) * (stiffness ε p s * x s)|
        ≤ ∫ s in T..c, |(c - s) * (stiffness ε p s * x s)| := by
          simpa [Real.norm_eq_abs, abs_mul] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun s => (c - s) * (stiffness ε p s * x s)) hcT
      _ ≤ ∫ s in T..c, (1 + c - T) * ((1 + (s - T)) * stiffness ε p s) * φ c := by
          apply intervalIntegral.integral_mono_on hcT
          · exact (((continuous_const.sub continuous_id).mul
              ((continuous_stiffness hp.le).mul hx.1.continuous)).abs).intervalIntegrable T c
          · exact ((continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const)).mul (continuous_stiffness hp.le))).mul continuous_const).intervalIntegrable T c
          · intro s hs
            have hsT : T ≤ s := hs.1
            have hsc : s ≤ c := hs.2
            have hxs : |x s| ≤ φ c * (1 + s - T) := by
              have h := hmax' s ⟨hsT, le_trans hsc hc.2⟩
              rw [hφ] at h
              simp only [] at h
              rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 + s - T)] at h
              linarith [h]
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ c - s),
              abs_of_pos (stiffness_pos ε p s)]
            calc (c - s) * (stiffness ε p s * |x s|)
                ≤ (1 + c - T) * (stiffness ε p s * (φ c * (1 + s - T))) := by
                  apply mul_le_mul (by linarith) _ (mul_nonneg (stiffness_pos ε p s).le (abs_nonneg _)) (by linarith)
                  exact mul_le_mul_of_nonneg_left hxs (stiffness_pos ε p s).le
              _ = (1 + c - T) * ((1 + (s - T)) * stiffness ε p s) * φ c := by ring
      _ = (1 + c - T) * φ c * ∫ s in T..c, (1 + (s - T)) * stiffness ε p s := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
          ring
      _ ≤ φ c * (1 + c - T) * (1 / 2) := by
          have hle : ∫ s in T..c, (1 + (s - T)) * stiffness ε p s < 1 / 2 := by
            refine lt_of_le_of_lt ?_ hsmall
            rw [intervalIntegral.integral_of_le hcT]
            refine le_trans (setIntegral_mono_set (s := Ioc T c)
              ?_ ?_ ?_) le_rfl
            · exact (by
                have h0 : IntegrableOn (stiffness ε p) (Ici T) := by
                  rw [integrableOn_Ici_iff_integrableOn_Ioi]
                  exact (integrableOn_stiffness hε hp).mono_set
                    (fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith [hs, hT1])
                have h1 : IntegrableOn (fun s => (s - T) * stiffness ε p s) (Ici T) :=
                  integrableOn_ktMoment_integrand hε hp (by linarith)
                refine IntegrableOn.congr_fun (h0.add h1) (fun s _ => ?_) measurableSet_Ici
                simp [Pi.add_apply]
                ring)
            · refine ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => ?_)
              have hs' : T ≤ s := hs
              exact mul_nonneg (by linarith) (stiffness_pos ε p s).le
            · exact ae_of_all volume (fun s hs => hs.1.le)
          have hnn : 0 ≤ ∫ s in T..c, (1 + (s - T)) * stiffness ε p s := by
            apply intervalIntegral.integral_nonneg_of_ae_restrict hcT
            refine ae_restrict_of_forall_mem measurableSet_Icc (fun s hs => ?_)
            have hs' : T ≤ s := hs.1
            exact mul_nonneg (by linarith) (stiffness_pos ε p s).le
          have hmul := mul_le_mul_of_nonneg_left hle.le
            (mul_nonneg hden.le hφcnn)
          linarith [hmul]
  have hφbound : φ c ≤ 2 * (|x T| + |deriv x T|) := by
    have hxc : |x c| ≤ |x T| + (c - T) * |deriv x T|
        + φ c * (1 + c - T) * (1 / 2) := by
      calc |x c| = |x T + (c - T) * deriv x T
            - ∫ s in T..c, (c - s) * (stiffness ε p s * x s)| := by rw [htay]
        _ ≤ |x T| + (c - T) * |deriv x T|
            + |∫ s in T..c, (c - s) * (stiffness ε p s * x s)| := by
            refine le_trans (abs_sub _ _) ?_
            gcongr
            · exact le_trans (abs_add _ _) (by
                gcongr
                rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ c - T)])
        _ ≤ |x T| + (c - T) * |deriv x T| + φ c * (1 + c - T) * (1 / 2) := by
            linarith [hIntBound]
    have hφeq : φ c * (1 + c - T) = |x c| := by
      rw [hφ]
      simp only []
      field_simp
    nlinarith [hxc, hφeq, hden, abs_nonneg (x T), abs_nonneg (deriv x T), hcT]
  have htφ : φ t ≤ 2 * (|x T| + |deriv x T|) :=
    le_trans (hmax' t ⟨ht, le_rfl⟩) hφbound
  rw [hφ] at htφ
  simp only [] at htφ
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 + t - T)] at htφ
  linarith [htφ]


/-- **Asymptotic line.** Every solution satisfies `x(t) - b t → a` and
`x'(t) → b` for some constants `a, b`; it is bounded on a tail iff `b = 0`. -/
theorem exists_asymptotic_line {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {x : ℝ → ℝ} (hx : IsSolution (stiffness ε p) x) :
    ∃ a b, Tendsto (fun t => x t - b * t) atTop (𝓝 a)
      ∧ Tendsto (deriv x) atTop (𝓝 b)
      ∧ ((∃ C, ∀ t ≥ 1, |x t| ≤ C) ↔ b = 0) := by
  obtain ⟨T, hT1, C, hC, hbound⟩ := exists_linear_bound hε hp hx
  have hqcont : Continuous (stiffness ε p) := continuous_stiffness hp.le
  -- integrability of q*x and s*q*x on Ici T
  have hInt1 : IntegrableOn (fun s => C * (1 + (s - T)) * stiffness ε p s) (Ici T) := by
    have h0 : IntegrableOn (stiffness ε p) (Ici T) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_stiffness hε hp).mono_set
        (fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith [hs, hT1])
    have h1 : IntegrableOn (fun s => (s - T) * stiffness ε p s) (Ici T) :=
      integrableOn_ktMoment_integrand hε hp (by linarith)
    refine IntegrableOn.congr_fun ((h0.add h1).const_mul C) (fun s _ => ?_) measurableSet_Ici
    simp [Pi.add_apply]
    ring
  have hqxInt : IntegrableOn (fun s => stiffness ε p s * x s) (Ici T) := by
    refine hInt1.mono' ((hqcont.mul hx.1.continuous).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => ?_)
    have hs' : T ≤ s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stiffness_pos ε p s)]
    calc stiffness ε p s * |x s|
        ≤ stiffness ε p s * (C * (1 + s - T)) :=
          mul_le_mul_of_nonneg_left (hbound s hs') (stiffness_pos ε p s).le
      _ = C * (1 + (s - T)) * stiffness ε p s := by ring
  have hs2Int : IntegrableOn (fun s => s ^ 2 * stiffness ε p s) (Ioi 0) := by
    have h := integrableOn_Ioi_zero_rpow_mul_stiffness hε hp (k := 2) (by norm_num)
    simpa [pow_two] using h
  have hInt2 : IntegrableOn (fun s => C * (s * (1 + (s - T))) * stiffness ε p s) (Ici T) := by
    have hm : ∀ k : ℝ, 0 ≤ k →
        IntegrableOn (fun s => s ^ k * stiffness ε p s) (Ici T) := by
      intro k hk
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_zero_rpow_mul_stiffness hε hp hk).mono_set
        (fun s hs => by simp only [mem_Ioi] at hs ⊢; linarith [hs, hT1])
    have h1 := hm 1 zero_le_one
    have h2 := hm 2 (by norm_num)
    simp only [Real.rpow_one] at h1
    have h2' : IntegrableOn (fun s => s ^ 2 * stiffness ε p s) (Ici T) := by
      simpa [pow_two] using h2
    refine IntegrableOn.congr_fun
      (((h1.add h2').sub (h1.const_mul T)).const_mul C) (fun s _ => ?_) measurableSet_Ici
    simp [Pi.add_apply, Pi.sub_apply]
    ring
  have hsxInt : IntegrableOn (fun s => s * (stiffness ε p s * x s)) (Ici T) := by
    refine hInt2.mono' (((continuous_id.mul (hqcont.mul hx.1.continuous))).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici (fun s hs => ?_)
    have hs' : T ≤ s := hs
    have hs0 : 0 ≤ s := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs0,
      abs_of_pos (stiffness_pos ε p s)]
    calc s * (stiffness ε p s * |x s|)
        ≤ s * (stiffness ε p s * (C * (1 + s - T))) := by
          apply mul_le_mul_of_nonneg_left _ hs0
          exact mul_le_mul_of_nonneg_left (hbound s hs') (stiffness_pos ε p s).le
      _ = C * (s * (1 + (s - T))) * stiffness ε p s := by ring
  set b : ℝ := deriv x T - ∫ s in Ici T, stiffness ε p s * x s with hb
  set a : ℝ := x T - T * deriv x T + ∫ s in Ici T, s * (stiffness ε p s * x s) with ha
  -- derivative tends to b
  have hderiv : Tendsto (deriv x) atTop (𝓝 b) := by
    have hIntIoi : IntegrableOn (fun s => stiffness ε p s * x s) (Ioi T) := by
      rwa [← integrableOn_Ici_iff_integrableOn_Ioi]
    have hlim := intervalIntegral_tendsto_integral_Ioi T hIntIoi tendsto_id
    have heq : ∀ᶠ t in atTop, deriv x t
        = deriv x T - ∫ s in T..t, stiffness ε p s * x s := by
      filter_upwards [eventually_ge_atTop T] with t ht
      have h := integral_eq_sub_of_hasDerivAt
        (f := deriv x) (f' := fun s => -(stiffness ε p s * x s))
        (fun s _ => hx.2 s)
        ((hqcont.mul hx.1.continuous).neg.intervalIntegrable T t)
      simp only [] at h
      rw [intervalIntegral.integral_neg] at h
      linarith [h]
    refine Tendsto.congr' (heq.mono fun t h => h.symm) ?_
    have : Tendsto (fun t => deriv x T - ∫ s in T..t, stiffness ε p s * x s)
        atTop (𝓝 (deriv x T - ∫ s in Ioi T, stiffness ε p s * x s)) :=
      tendsto_const_nhds.sub hlim
    rwa [← integral_Ici_eq_integral_Ioi] at this
  -- tail term t * ∫_{Ici t} q x → 0
  have htail0 : Tendsto (fun t => t * ∫ s in Ici t, stiffness ε p s * x s)
      atTop (𝓝 0) := by
    have hs2tail : Tendsto (fun t => ∫ s in Ici t, s ^ 2 * stiffness ε p s)
        atTop (𝓝 0) := by
      have hlim := intervalIntegral_tendsto_integral_Ioi 0 hs2Int tendsto_id
      have heq : ∀ᶠ t in atTop, ∫ s in Ici t, s ^ 2 * stiffness ε p s
          = (∫ s in Ioi 0, s ^ 2 * stiffness ε p s)
            - ∫ s in (0)..t, s ^ 2 * stiffness ε p s := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [integral_Ici_eq_integral_Ioi, intervalIntegral.integral_of_le ht.le]
        have hunion : Ioc 0 t ∪ Ioi t = Ioi 0 := Ioc_union_Ioi_eq_Ioi ht.le
        have hdisj : Disjoint (Ioc 0 t) (Ioi t) := by
          rw [Set.disjoint_left]
          intro s hs1 hs2
          simp only [mem_Ioc] at hs1
          simp only [mem_Ioi] at hs2
          linarith
        have h := setIntegral_union hdisj measurableSet_Ioi
          (hs2Int.mono_set (fun s hs => hs.1))
          (hs2Int.mono_set (fun s hs => lt_trans ht hs))
        rw [hunion] at h
        linarith [h]
      refine Tendsto.congr' (heq.mono fun t h => h.symm) ?_
      have hlim2 := (tendsto_const_nhds (x := ∫ s in Ioi 0, s ^ 2 * stiffness ε p s)).sub hlim
      rwa [sub_self] at hlim2
    apply squeeze_zero_norm' _ (by
      simpa using hs2tail.const_mul (2 * C))
    filter_upwards [eventually_ge_atTop (max T 1)] with t ht
    have htT : T ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have hqxIci : IntegrableOn (fun s => stiffness ε p s * x s) (Ici t) :=
      hqxInt.mono_set (fun s hs => le_trans htT hs)
    calc ‖t * ∫ s in Ici t, stiffness ε p s * x s‖
        = t * |∫ s in Ici t, stiffness ε p s * x s| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ t)]
      _ ≤ t * ∫ s in Ici t, |stiffness ε p s * x s| := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          simpa [Real.norm_eq_abs, abs_mul] using
            norm_integral_le_integral_norm (μ := volume.restrict (Ici t)) (fun s => stiffness ε p s * x s)
      _ = ∫ s in Ici t, t * |stiffness ε p s * x s| := by
          rw [← smul_eq_mul, ← MeasureTheory.integral_smul]
          apply setIntegral_congr_fun measurableSet_Ici
          intro s _
          simp [smul_eq_mul]
      _ ≤ ∫ s in Ici t, (2 * C) * (s ^ 2 * stiffness ε p s) := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ici ?_
          · exact IntegrableOn.congr_fun ((hqxIci.norm).const_mul t)
              (fun s _ => by simp [Real.norm_eq_abs, abs_mul]) measurableSet_Ici
          · exact ((hs2Int.mono_set (Ici_subset_Ioi.mpr (by linarith : (0:ℝ) < t))).const_mul (2 * C))
          · intro s hs
            have hs' : t ≤ s := hs
            rw [abs_mul, abs_of_pos (stiffness_pos ε p s)]
            calc t * (stiffness ε p s * |x s|)
                ≤ t * (stiffness ε p s * (C * (1 + s - T))) := by
                  apply mul_le_mul_of_nonneg_left _ (by linarith)
                  exact mul_le_mul_of_nonneg_left (hbound s (le_trans htT hs'))
                    (stiffness_pos ε p s).le
              _ ≤ (2 * C) * (s ^ 2 * stiffness ε p s) := by
                  have h1 : t * (1 + s - T) ≤ 2 * s ^ 2 := by
                    nlinarith [hs', ht1, hT1, sq_nonneg (s - t)]
                  have h2 : 0 ≤ stiffness ε p s := (stiffness_pos ε p s).le
                  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hC h2)]
      _ = (2 * C) * ∫ s in Ici t, s ^ 2 * stiffness ε p s := by
          rw [← smul_eq_mul (α := ℝ) (a := 2 * C) (a' := ∫ s in Ici t, s ^ 2 * stiffness ε p s),
            ← MeasureTheory.integral_smul]
          apply setIntegral_congr_fun measurableSet_Ici
          intro s _
          simp [smul_eq_mul]
  -- main limit
  have hmain : Tendsto (fun t => x t - b * t) atTop (𝓝 a) := by
    have hsxIoi : IntegrableOn (fun s => s * (stiffness ε p s * x s)) (Ioi T) := by
      rwa [← integrableOn_Ici_iff_integrableOn_Ioi]
    have hlim := intervalIntegral_tendsto_integral_Ioi T hsxIoi tendsto_id
    have heq : ∀ᶠ t in atTop, x t - b * t
        = (x T - T * deriv x T) + (∫ s in T..t, s * (stiffness ε p s * x s))
          + t * ∫ s in Ici t, stiffness ε p s * x s := by
      filter_upwards [eventually_ge_atTop T] with t ht
      have htay := taylor_forward hqcont hx T t
      have hsplitInt : ∫ s in T..t, (t - s) * (stiffness ε p s * x s) ∂volume
          = t * ∫ s in T..t, stiffness ε p s * x s ∂volume
            - ∫ s in T..t, s * (stiffness ε p s * x s) ∂volume := by
        conv_rhs => rw [← intervalIntegral.integral_const_mul t
          (fun s => stiffness ε p s * x s)]
        rw [← intervalIntegral.integral_sub (a := T) (b := t) (μ := volume)
          ((hqcont.mul hx.1.continuous).intervalIntegrable T t |>.const_mul t)
          (((by exact continuous_id.mul (hqcont.mul hx.1.continuous) : Continuous fun s : ℝ => s * (stiffness ε p s * x s))).intervalIntegrable T t)]
        apply intervalIntegral.integral_congr
        intro s _
        simp only [id_eq, Pi.sub_apply]
        ring
      have hsplit : ∫ s in Ici T, stiffness ε p s * x s ∂volume
          = ∫ s in T..t, stiffness ε p s * x s ∂volume
            + ∫ s in Ici t, stiffness ε p s * x s ∂volume := by
        rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
          intervalIntegral.integral_of_le ht]
        have hunion : Ioc T t ∪ Ioi t = Ioi T := Ioc_union_Ioi_eq_Ioi ht
        have hdisj : Disjoint (Ioc T t) (Ioi t) := by
          rw [Set.disjoint_left]
          intro s hs1 hs2
          simp only [mem_Ioc] at hs1
          simp only [mem_Ioi] at hs2
          linarith
        have hqxIoi : IntegrableOn (fun s => stiffness ε p s * x s) (Ioi T) := by
          rwa [← integrableOn_Ici_iff_integrableOn_Ioi]
        have h := setIntegral_union hdisj measurableSet_Ioi
          (hqxIoi.mono_set (fun s hs => hs.1))
          (hqxIoi.mono_set (fun s hs => lt_of_le_of_lt ht hs))
        rw [hunion] at h
        exact h
      rw [hb]
      linear_combination htay - hsplitInt + t * hsplit
    refine Tendsto.congr' (heq.mono fun t h => h.symm) ?_
    have hsum : Tendsto (fun t => (x T - T * deriv x T)
        + (∫ s in T..t, s * (stiffness ε p s * x s) ∂volume)
        + t * ∫ s in Ici t, stiffness ε p s * x s ∂volume)
        atTop (𝓝 ((x T - T * deriv x T)
          + ∫ s in Ioi T, s * (stiffness ε p s * x s) ∂volume + 0)) := by
      simpa only [id_eq] using
        ((tendsto_const_nhds (x := x T - T * deriv x T)).add hlim).add htail0
    rw [← integral_Ici_eq_integral_Ioi, add_zero] at hsum
    refine hsum.congr (fun t => ?_)
    simp [add_assoc]
  refine ⟨a, b, hmain, hderiv, ?_⟩
  constructor
  · rintro ⟨K, hK⟩
    by_contra hb0
    have hev := hmain.eventually (Metric.ball_mem_nhds a one_pos)
    rw [eventually_atTop] at hev
    obtain ⟨T0, hT0⟩ := hev
    obtain ⟨t, ht⟩ := exists_nat_gt (max (max T0 1) ((K + |a| + 1) / |b|))
    have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_of_le_left (le_max_right _ _)) ht.le
    have htT0 : T0 ≤ t := le_trans (le_max_of_le_left (le_max_left _ _)) ht.le
    have hdist := hT0 t htT0
    rw [Real.dist_eq] at hdist
    have hxb : |x t - b * t| ≤ |a| + 1 := by
      have h2 : |x t - b * t| ≤ |a| + |x t - b * t - a| := by
        calc |x t - b * t| = |a + (x t - b * t - a)| := by congr 1; ring
          _ ≤ |a| + |x t - b * t - a| := abs_add _ _
      have h3 : |x t - b * t - a| < 1 := hdist
      linarith
    have hbt : K + |a| + 1 < |b| * t := by
      have h := lt_of_le_of_lt (le_max_right _ _) ht
      rw [div_lt_iff₀ (abs_pos.mpr hb0)] at h
      linarith [h]
    have hle : |b| * t ≤ |x t| + |a| + 1 := by
      calc |b| * t = |b * t| := by
            simp [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ t)]
        _ = |x t - (x t - b * t)| := by congr 1; ring
        _ ≤ |x t| + |x t - b * t| := abs_sub _ _
        _ ≤ |x t| + |a| + 1 := by linarith [hxb]
    have := hK t ht1
    linarith
  · intro hb0
    rw [hb0] at hmain
    simp only [zero_mul, sub_zero] at hmain
    have hev := hmain.eventually (Metric.ball_mem_nhds a one_pos)
    rw [eventually_atTop] at hev
    obtain ⟨T0, hT0⟩ := hev
    obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (le_max_left 1 T0)) hx.1.continuous.abs.continuousOn
    refine ⟨max |x c| (|a| + 1), fun t ht => ?_⟩
    rcases le_or_lt t (max 1 T0) with hle | hlt
    · exact le_trans (hmax ⟨ht, hle⟩) (le_max_left _ _)
    · have hdist := hT0 t (le_trans (le_max_right _ _) hlt.le)
      rw [Real.dist_eq] at hdist
      have h2 : |x t| ≤ |a| + |x t - a| := by
        calc |x t| = |a + (x t - a)| := by congr 1; ring
          _ ≤ |a| + |x t - a| := abs_add _ _
      have h3 : |x t - a| < 1 := hdist
      exact le_trans (by linarith : |x t| ≤ |a| + 1) (le_max_right _ _)

end AgingSpring
