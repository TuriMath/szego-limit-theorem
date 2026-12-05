import Theorems.SzegoLimitTheorem.Equiv

open MeasureTheory Complex Filter Topology Polynomial
open scoped Matrix

namespace TuriMath.SzegoLimitTheorem.Lower

open TuriMath.SzegoLimitTheorem.Equiv

noncomputable def poly {n : ℕ} (x : Fin n → ℂ) : ℂ[X] := ∑ l : Fin n, C (x l) * X ^ (l : ℕ)

lemma trig_eq_eval {n : ℕ} (x : Fin n → ℂ) (θ : ℝ) :
    trig x θ = (poly x).eval (circleMap 0 1 θ) := by
  simp only [trig, poly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, circleMap,
    zero_add, Complex.ofReal_one, one_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Complex.exp_nat_mul]; congr 2; ring

lemma poly_monic {n : ℕ} (x : Fin (n + 1) → ℂ) (hx : x (Fin.last n) = 1) : (poly x).Monic := by
  unfold poly
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, hx, map_one, one_mul, Fin.val_castSucc]
  rw [add_comm]
  apply Polynomial.monic_X_pow_add
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun l _ => ?_
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast l.2

lemma countable_circle (r : ℂ) : {θ : ℝ | circleMap 0 1 θ = r}.Countable := by
  by_cases h : ∃ θ0 : ℝ, circleMap 0 1 θ0 = r
  · obtain ⟨θ0, h0⟩ := h
    refine (Set.countable_range (fun k : ℤ => θ0 + 2 * Real.pi * k)).mono ?_
    intro θ hθ
    simp only [Set.mem_setOf_eq, circleMap, zero_add, Complex.ofReal_one, one_mul] at hθ h0
    rw [← h0, Complex.exp_eq_exp_iff_exists_int] at hθ
    obtain ⟨k, hk⟩ := hθ
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    simp only
    linarith
  · have : {θ : ℝ | circleMap 0 1 θ = r} = ∅ := by
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨θ, h'⟩
    rw [this]; exact Set.countable_empty

lemma ae_ne_zero (P : ℂ[X]) (hP : P ≠ 0) : ∀ᵐ θ : ℝ, P.eval (circleMap 0 1 θ) ≠ 0 := by
  have hfin : {θ : ℝ | P.eval (circleMap 0 1 θ) = 0} ⊆
      ⋃ r ∈ P.roots.toFinset, {θ : ℝ | circleMap 0 1 θ = r} := by
    intro θ hθ
    simp only [Set.mem_setOf_eq] at hθ
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Multiset.mem_toFinset]
    exact ⟨_, (Polynomial.mem_roots hP).2 hθ, rfl⟩
  have hc : ({θ : ℝ | P.eval (circleMap 0 1 θ) = 0}).Countable :=
    ((P.roots.toFinset.countable_toSet).biUnion fun r _ => countable_circle r).mono hfin
  have : volume {θ : ℝ | P.eval (circleMap 0 1 θ) = 0} = 0 := hc.measure_zero _
  simpa [ae_iff] using this


theorem lower_bound (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
    (hpos : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ)
    (hlog : IntervalIntegrable (fun θ => Real.log (w θ)) volume 0 (2 * Real.pi))
    {n : ℕ} (x : Fin (n + 1) → ℂ) (hx : x (Fin.last n) = 1) :
    B.geomMean w ≤ 1 / (2 * Real.pi) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set P := poly x with hP
  have hmon : P.Monic := poly_monic x hx
  have hP0 : P ≠ 0 := hmon.ne_zero
  set g : ℝ → ℝ := fun θ => Real.log ‖P.eval (circleMap 0 1 θ)‖ with hg
  have hgi : IntervalIntegrable g volume 0 (2 * Real.pi) := P.intervalIntegrable_mahlerMeasure
  have hg0 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have h1 : 1 ≤ P.mahlerMeasure :=
      Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by simp [hmon.leadingCoeff])
    have h2 : 0 ≤ P.logMahlerMeasure := by
      rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]; exact Real.log_nonneg h1
    rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def] at h2
    rw [smul_eq_mul] at h2
    exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hpi)).1 h2
  set f : ℝ → ℝ := fun θ => Real.log (w θ) + 2 * g θ with hf
  have hfi : IntervalIntegrable f volume 0 (2 * Real.pi) := hlog.add (hgi.const_mul 2)
  set m : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ with hm
  have hfm : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 2 * Real.pi * m := by
    rw [hm]; field_simp
  set h : ℝ → ℝ := fun θ => w θ * Complex.normSq (trig x θ) with hh
  have hhi : IntervalIntegrable h volume 0 (2 * Real.pi) := by
    refine hw.mul_continuousOn ?_
    exact (Complex.continuous_normSq.comp (trig_continuous x)).continuousOn
  have hnz := ae_ne_zero P hP0
  -- pointwise tangent-line bound
  have hpt : (fun θ => Real.exp m * (1 + (f θ - m))) ≤ᵐ[volume.restrict (Set.Icc 0 (2 * Real.pi))] h := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hpos, hnz] with θ h1 h2 hθ
    have hw' := h1 hθ
    have hP' : 0 < ‖P.eval (circleMap 0 1 θ)‖ := norm_pos_iff.2 h2
    have hy : h θ = Real.exp (f θ) := by
      simp only [hh, hf, hg]
      rw [Real.exp_add, Real.exp_log hw', show 2 * Real.log ‖P.eval (circleMap 0 1 θ)‖ =
        Real.log (‖P.eval (circleMap 0 1 θ)‖ ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity), Complex.normSq_eq_norm_sq, trig_eq_eval]
    rw [hy]
    have := Real.add_one_le_exp (f θ - m)
    calc Real.exp m * (1 + (f θ - m)) ≤ Real.exp m * Real.exp (f θ - m) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos m).le; linarith
      _ = Real.exp (f θ) := by rw [← Real.exp_add]; congr 1; ring
  have hint1 : IntervalIntegrable (fun θ => Real.exp m * (1 + (f θ - m))) volume 0 (2 * Real.pi) := by
    exact (((intervalIntegrable_const).add (hfi.sub intervalIntegrable_const))).const_mul _
  have hmono := intervalIntegral.integral_mono_ae_restrict hle hint1 hhi hpt
  have hcalc : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp m * (1 + (f θ - m)) =
      Real.exp m * (2 * Real.pi) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (hfi.sub intervalIntegrable_const), intervalIntegral.integral_sub hfi intervalIntegrable_const,
      hfm]
    simp
  rw [hcalc] at hmono
  -- compare with geomMean
  have hG : B.geomMean w ≤ Real.exp m := by
    unfold B.geomMean
    apply Real.exp_le_exp.2
    have : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (w θ)) + 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      simp only [hf]
      rw [intervalIntegral.integral_add hlog (hgi.const_mul 2), intervalIntegral.integral_const_mul]
    have hm' : m = (2 * Real.pi)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (w θ)) +
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) := by rw [hm, this]
    rw [hm', one_div]
    have : 0 ≤ (2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) := by positivity
    nlinarith
  calc B.geomMean w ≤ Real.exp m := hG
    _ = 1 / (2 * Real.pi) * (Real.exp m * (2 * Real.pi)) := by field_simp
    _ ≤ 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ := by
        gcongr

end TuriMath.SzegoLimitTheorem.Lower
