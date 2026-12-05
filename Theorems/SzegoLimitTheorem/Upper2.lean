import Theorems.SzegoLimitTheorem.Upper

open MeasureTheory Complex Filter Topology Polynomial
open TuriMath.SzegoLimitTheorem.Equiv TuriMath.SzegoLimitTheorem.Upper

namespace TuriMath.SzegoLimitTheorem.Upper2

noncomputable section

/-- Step 1 of the upper bound: approximants of `u = log w` in the good form. -/
lemma good_seq (u : ℝ → ℝ) (hu : IntervalIntegrable u volume 0 (2 * Real.pi)) (L : ℝ)
    (hL : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → L ≤ u θ) :
    ∃ (R : ℕ → ℂ[X]) (c : ℕ → ℝ), (∀ j, (R j).coeff 0 = 0) ∧
      (∀ (j : ℕ) (θ : ℝ), L - 1 ≤ c j + 2 * ((R j).eval (Complex.exp (-(θ * I)))).re) ∧
      (∀ j, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |u θ - (c j + 2 * ((R j).eval (Complex.exp (-(θ * I)))).re)| ≤ 1 / ((j : ℝ) + 1)) := by
  have hex : ∀ j : ℕ, ∃ (R : ℂ[X]) (c : ℝ), R.coeff 0 = 0 ∧
      (∀ θ : ℝ, L - 1 ≤ c + 2 * (R.eval (Complex.exp (-(θ * I)))).re) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |u θ - (c + 2 * (R.eval (Complex.exp (-(θ * I)))).re)| ≤ 1 / ((j : ℝ) + 1) :=
    fun j => approx_good u hu L hL (1 / ((j : ℝ) + 1)) (by positivity)
  choose R c h1 h2 h3 using hex
  exact ⟨R, c, h1, h2, h3⟩

lemma upper_bdd (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
    (hlog : IntervalIntegrable (fun θ => Real.log (w θ)) volume 0 (2 * Real.pi))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → ε ≤ w θ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x (Fin.last n) = 1 ∧
      1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) ≤
        B.geomMean w + δ := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set u : ℝ → ℝ := fun θ => Real.log (w θ) with hu
  set L : ℝ := Real.log ε with hL
  have hLu : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → L ≤ u θ := by
    filter_upwards [hε] with θ h hm
    exact Real.log_le_log hε0 (h hm)
  have hwpos : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ := by
    filter_upwards [hε] with θ h hm
    exact lt_of_lt_of_le hε0 (h hm)
  obtain ⟨R, c, hR0, hRL, hRint⟩ := good_seq u hlog L hLu
  set g : ℕ → ℝ → ℝ := fun j θ => c j + 2 * ((R j).eval (Complex.exp (-(θ * I)))).re with hg
  have hgc : ∀ j, Continuous (g j) := by
    intro j
    have : Continuous (fun θ : ℝ => (R j).eval (Complex.exp (-(θ * I)))) :=
      (R j).continuous.comp (by fun_prop)
    simp only [hg]; fun_prop
  -- the constants are the means
  have hcmean : ∀ j, c j = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g j θ := by
    intro j
    have hint : IntervalIntegrable (fun θ : ℝ => (R j).eval (Complex.exp (-(θ * I))) |>.re) volume 0
        (2 * Real.pi) := by
      have : Continuous (fun θ : ℝ => (R j).eval (Complex.exp (-(θ * I)))) :=
        (R j).continuous.comp (by fun_prop)
      exact (Complex.continuous_re.comp this).intervalIntegrable _ _
    simp only [hg]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint.const_mul 2),
      intervalIntegral.integral_const_mul, mean_zero (R j) (hR0 j)]
    simp; field_simp
  -- integrability facts
  have hgi : ∀ j, IntervalIntegrable (g j) volume 0 (2 * Real.pi) :=
    fun j => (hgc j).intervalIntegrable _ _
  have hdiff : ∀ j, IntervalIntegrable (fun θ => |u θ - g j θ|) volume 0 (2 * Real.pi) :=
    fun j => (hlog.sub (hgi j)).abs
  -- convergence of the constants
  have hcconv : Tendsto c atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ)) := by
    have hb : Tendsto (fun j : ℕ => (2 * Real.pi)⁻¹ * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * Real.pi)⁻¹
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hb)
    rw [hcmean j, ← mul_sub, ← intervalIntegral.integral_sub (hgi j) hlog, Real.norm_eq_abs,
      abs_mul, abs_of_pos (inv_pos.2 hpi)]
    gcongr
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    have := hRint j
    simp only [hg]
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), |g j θ - u θ| = ∫ θ in (0 : ℝ)..(2 * Real.pi), |u θ - g j θ| := by
          refine intervalIntegral.integral_congr fun θ _ => abs_sub_comm _ _
      _ ≤ _ := this
  -- L¹ convergence, in measure, and an a.e. convergent subsequence
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi)) with hμ
  have hL1 : Tendsto (fun j => eLpNorm (g j - u) 1 μ) atTop (𝓝 0) := by
    have hb : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le) ?_
    intro j
    have hint : Integrable (fun θ => g j θ - u θ) μ := (hgi j).1.sub hlog.1
    show eLpNorm (fun θ => g j θ - u θ) 1 μ ≤ _
    rw [eLpNorm_one_eq_lintegral_eNorm hint.1]
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
    apply ENNReal.ofReal_le_ofReal
    have := hRint j
    rw [intervalIntegral.integral_of_le hle] at this
    calc ∫ θ, ‖(g j - u) θ‖ ∂μ = ∫ θ in Set.Ioc 0 (2 * Real.pi), |u θ - g j θ| := by
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          simp [abs_sub_comm]
      _ ≤ _ := this
  have hinm : TendstoInMeasure μ g atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1
  obtain ⟨ψ, hψ, hae⟩ := hinm.exists_seq_tendsto_ae
  -- dominated convergence for `exp (u - g)`
  have hwμ : ∀ᵐ θ ∂μ, 0 < w θ := by
    rw [hμ, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hwpos] with θ h hm using h ⟨hm.1.le, hm.2⟩
  have hDCT : Tendsto (fun i => ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u θ - g (ψ i) θ)) atTop
      (𝓝 (2 * Real.pi)) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun i θ => Real.exp (u θ - g (ψ i) θ)) (f := fun _ => (1 : ℝ))
      (fun θ => w θ * Real.exp (1 - L))
      (fun i => Real.continuous_exp.comp_aestronglyMeasurable
        (hlog.1.aestronglyMeasurable.sub (hgc (ψ i)).aestronglyMeasurable))
      (hw.1.mul_const _)
      (fun i => by
        filter_upwards [hwμ] with θ hθ
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 := hRL (ψ i) θ
        have h2 : u θ - g (ψ i) θ ≤ u θ - (L - 1) := by simp only [hg]; linarith
        calc Real.exp (u θ - g (ψ i) θ) ≤ Real.exp (u θ - (L - 1)) := Real.exp_le_exp.2 h2
          _ = w θ * Real.exp (1 - L) := by
            rw [show u θ - (L - 1) = u θ + (1 - L) by ring, Real.exp_add]
            simp only [hu]; rw [Real.exp_log hθ])
      (by
        filter_upwards [hae] with θ hθ
        have : Tendsto (fun i => u θ - g (ψ i) θ) atTop (𝓝 (u θ - u θ)) :=
          tendsto_const_nhds.sub hθ
        rw [sub_self] at this
        have h2 := (Real.continuous_exp.tendsto 0).comp this
        rw [Real.exp_zero] at h2
        exact h2)
    simp only [hμ] at this
    simp only [intervalIntegral.integral_of_le hle]
    simpa [Real.volume_real_Ioc_of_le hle] using this
  -- the limit of the bounds
  set G : ℝ := B.geomMean w with hG
  have hGpos : 0 < G := Real.exp_pos _
  have hGeq : G = Real.exp ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) := by
    simp only [hG, B.geomMean, hu, one_div]
  have hb : Tendsto (fun i => Real.exp (c (ψ i)) *
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u θ - g (ψ i) θ))) atTop (𝓝 G) := by
    have h1 : Tendsto (fun i => Real.exp (c (ψ i))) atTop (𝓝 G) := by
      rw [hGeq]
      exact (Real.continuous_exp.tendsto _).comp (hcconv.comp hψ.tendsto_atTop)
    have h2 := (hDCT.const_mul (2 * Real.pi)⁻¹)
    rw [inv_mul_cancel₀ hpi.ne'] at h2
    simpa using h1.mul h2
  obtain ⟨i, hi⟩ := (hb.eventually (gt_mem_nhds (by linarith : G < G + δ / 2))).exists
  set κ : ℝ := δ / (2 * (G + δ / 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨N, x, hx, hn⟩ := poly_bound (R (ψ i)) (hR0 (ψ i)) κ hκ0
  refine ⟨N, x, hx, ?_⟩
  set E : ℝ → ℝ := fun θ => Real.exp (-(2 * ((R (ψ i)).eval (Complex.exp (-(θ * I)))).re)) with hE
  have hEc : Continuous E := by
    have : Continuous (fun θ : ℝ => (R (ψ i)).eval (Complex.exp (-(θ * I)))) :=
      (R (ψ i)).continuous.comp (by fun_prop)
    simp only [hE]
    exact Real.continuous_exp.comp (by fun_prop)
  have hwE : IntervalIntegrable (fun θ => (1 + κ) * (w θ * E θ)) volume 0 (2 * Real.pi) :=
    (hw.mul_continuousOn hEc.continuousOn).const_mul _
  have hwN : IntervalIntegrable (fun θ => w θ * Complex.normSq (trig x θ)) volume 0
      (2 * Real.pi) := by
    refine hw.mul_continuousOn ?_
    exact (Complex.continuous_normSq.comp (trig_continuous x)).continuousOn
  have hmono : ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + κ) * (w θ * E θ) := by
    refine intervalIntegral.integral_mono_ae_restrict hle hwN hwE ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hwpos] with θ h hm
    have hw0 := (h hm).le
    calc w θ * Complex.normSq (trig x θ) ≤ w θ * ((1 + κ) * E θ) :=
          mul_le_mul_of_nonneg_left (hn θ) hw0
      _ = (1 + κ) * (w θ * E θ) := by ring
  have hEq : ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * E θ =
      Real.exp (c (ψ i)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u θ - g (ψ i) θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨{θ | θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ}, hwpos, fun θ hθ hmem => ?_⟩
    rw [Set.uIoc_of_le hle] at hmem
    have hθ0 := hθ ⟨hmem.1.le, hmem.2⟩
    simp only [hE, hg, hu]
    rw [← Real.exp_add]
    conv_lhs => rw [← Real.exp_log hθ0, ← Real.exp_add]
    congr 1; ring
  have hfin : 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) ≤
      (1 + κ) * (Real.exp (c (ψ i)) *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u θ - g (ψ i) θ))) := by
    calc 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ)
        ≤ 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + κ) * (w θ * E θ) := by
          gcongr
      _ = _ := by
          rw [intervalIntegral.integral_const_mul, hEq]; ring
  calc _ ≤ (1 + κ) * (Real.exp (c (ψ i)) *
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (u θ - g (ψ i) θ))) := hfin
    _ ≤ (1 + κ) * (G + δ / 2) := by gcongr
    _ = G + δ := by
        rw [hκ]; field_simp; ring

theorem upper_bound (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
    (hpos : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ)
    (hlog : IntervalIntegrable (fun θ => Real.log (w θ)) volume 0 (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x (Fin.last n) = 1 ∧
      1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) ≤
        B.geomMean w + δ := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set u : ℝ → ℝ := fun θ => Real.log (w θ) with hu
  -- truncations
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hε
  have hε0 : ∀ k, 0 < ε k := fun k => by simp only [hε]; positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    simp only [hε]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set wt : ℕ → ℝ → ℝ := fun k θ => max (w θ) (ε k) with hwt
  have hwti : ∀ k, IntervalIntegrable (wt k) volume 0 (2 * Real.pi) :=
    fun k => ⟨hw.1.sup (intervalIntegrable_const (c := ε k)).1, hw.2.sup (intervalIntegrable_const (c := ε k)).2⟩
  have hlogbd : ∀ k θ, 0 < w θ → |Real.log (wt k θ)| ≤ |u θ| := by
    intro k θ hθ
    simp only [hwt, hu]
    rcases le_total (ε k) (w θ) with h1 | h1
    · rw [max_eq_left h1]
    · rw [max_eq_right h1]
      have h2 : Real.log (w θ) ≤ Real.log (ε k) := Real.log_le_log hθ h1
      have h3 : Real.log (ε k) ≤ 0 := Real.log_nonpos (hε0 k).le (hε1 k)
      rw [abs_of_nonpos h3, abs_of_nonpos (h2.trans h3)]
      linarith
  have hwtlog : ∀ k, IntervalIntegrable (fun θ => Real.log (wt k θ)) volume 0 (2 * Real.pi) := by
    intro k
    have hmeas : AEStronglyMeasurable (fun θ => Real.log (wt k θ))
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      have : AEMeasurable (wt k) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        (hwti k).1.aestronglyMeasurable.aemeasurable
      exact (Real.measurable_log.comp_aemeasurable this).aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    refine Integrable.mono' hlog.1.norm hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hpos] with θ h hm
    exact hlogbd k θ (h ⟨hm.1.le, hm.2⟩)
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi)) with hμ
  have hwμ : ∀ᵐ θ ∂μ, 0 < w θ := by
    rw [hμ, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hpos] with θ h hm using h ⟨hm.1.le, hm.2⟩
  have hDCT : Tendsto (fun k => ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (wt k θ)) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ)) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k θ => Real.log (wt k θ)) (f := u) (fun θ => |u θ|)
      (fun k => (hwtlog k).1.aestronglyMeasurable) hlog.1.abs
      (fun k => by
        filter_upwards [hwμ] with θ hθ
        rw [Real.norm_eq_abs]; exact hlogbd k θ hθ)
      (by
        filter_upwards [hwμ] with θ hθ
        have hev : ∀ᶠ k in atTop, ε k < w θ :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hθ)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        simp only [hwt, hu]; rw [max_eq_left hk.le])
    simp only [hμ, intervalIntegral.integral_of_le hle] at this ⊢
    exact this
  set G : ℝ := B.geomMean w with hG
  have hGt : Tendsto (fun k => B.geomMean (wt k)) atTop (𝓝 G) := by
    have := (Real.continuous_exp.tendsto _).comp (hDCT.const_mul (1 / (2 * Real.pi)))
    exact this
  obtain ⟨k, hk⟩ := (hGt.eventually (gt_mem_nhds (by linarith : G < G + δ / 2))).exists
  obtain ⟨n, x, hx, hle'⟩ := upper_bdd (wt k) (hwti k) (hwtlog k) (hε0 k)
    (by
      filter_upwards with θ hθ
      exact le_max_right _ _) (half_pos hδ)
  refine ⟨n, x, hx, ?_⟩
  have hwtge : ∀ θ, w θ ≤ wt k θ := fun θ => le_max_left _ _
  have hint1 : IntervalIntegrable (fun θ => w θ * Complex.normSq (trig x θ)) volume 0
      (2 * Real.pi) :=
    hw.mul_continuousOn (Complex.continuous_normSq.comp (trig_continuous x)).continuousOn
  have hint2 : IntervalIntegrable (fun θ => wt k θ * Complex.normSq (trig x θ)) volume 0
      (2 * Real.pi) :=
    (hwti k).mul_continuousOn (Complex.continuous_normSq.comp (trig_continuous x)).continuousOn
  have hm : ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), wt k θ * Complex.normSq (trig x θ) :=
    intervalIntegral.integral_mono_on hle hint1 hint2
      (fun θ _ => mul_le_mul_of_nonneg_right (hwtge θ) (Complex.normSq_nonneg _))
  calc 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ)
      ≤ 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), wt k θ * Complex.normSq (trig x θ) := by
        gcongr
    _ ≤ B.geomMean (wt k) + δ / 2 := hle'
    _ ≤ G + δ := by linarith

end

end TuriMath.SzegoLimitTheorem.Upper2
