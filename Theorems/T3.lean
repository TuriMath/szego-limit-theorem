import Mathlib
open MeasureTheory Complex Filter Topology Set

noncomputable section
instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

lemma approx_cont (u : ℝ → ℝ) (hu : IntervalIntegrable u volume 0 (2 * Real.pi)) (L : ℝ)
    (hL : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → L ≤ u θ) (η : ℝ) (hη : 0 < η) :
    ∃ F : AddCircle (2 * Real.pi) → ℝ, Continuous F ∧ (∀ x, L ≤ F x) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), |u θ - F (θ : AddCircle (2 * Real.pi))| ≤ η := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have huI : IntegrableOn u (Ioc 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hu
  have hmem : MemLp (fun θ : ℝ => (u θ : ℂ)) 1 (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) := by
    rw [zero_add, memLp_one_iff_integrable]
    exact huI.ofReal
  have hUc := (hmem.memLp_liftIoc (T := 2 * Real.pi) (t := 0))
  have hint : Integrable (AddCircle.liftIoc (2 * Real.pi) 0 (fun θ : ℝ => (u θ : ℂ))) volume :=
    memLp_one_iff_integrable.1 hUc
  obtain ⟨g, hg, -⟩ := hint.exists_boundedContinuous_integral_sub_le (half_pos hη)
  refine ⟨fun x => max (g x).re L, ?_, fun x => le_max_right _ _, ?_⟩
  · exact (Complex.continuous_re.comp g.continuous).max continuous_const
  · have h1 : ∫ x, ‖AddCircle.liftIoc (2 * Real.pi) 0 (fun θ : ℝ => (u θ : ℂ)) x - g x‖ =
        ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), ‖(u θ : ℂ) - g (θ : AddCircle (2 * Real.pi))‖ := by
      rw [← AddCircle.integral_liftIoc_eq_intervalIntegral (T := 2 * Real.pi) (t := 0)
        (f := fun θ : ℝ => ‖(u θ : ℂ) - g (θ : AddCircle (2 * Real.pi))‖)]
      congr 1; funext x
      simp [AddCircle.liftIoc]
    rw [h1, zero_add] at hg
    refine le_trans ?_ (hg.trans (half_le_self hη.le))
    have hgc : Continuous (fun θ : ℝ => g (θ : AddCircle (2 * Real.pi))) :=
      g.continuous.comp (AddCircle.continuous_mk' _)
    have hgi : IntervalIntegrable (fun θ : ℝ => g (θ : AddCircle (2 * Real.pi))) volume 0
        (2 * Real.pi) := hgc.intervalIntegrable _ _
    have hFi : IntervalIntegrable (fun θ : ℝ => max (g (θ : AddCircle (2 * Real.pi))).re L) volume 0
        (2 * Real.pi) :=
      ((Complex.continuous_re.comp hgc).max continuous_const).intervalIntegrable _ _
    have hl : IntervalIntegrable (fun θ : ℝ => |u θ - max (g (θ : AddCircle (2 * Real.pi))).re L|)
        volume 0 (2 * Real.pi) := (hu.sub hFi).abs
    have hr : IntervalIntegrable
        (fun θ : ℝ => ‖(u θ : ℂ) - g (θ : AddCircle (2 * Real.pi))‖) volume 0 (2 * Real.pi) := by
      have : IntervalIntegrable (fun θ : ℝ => (u θ : ℂ)) volume 0 (2 * Real.pi) :=
        ⟨hu.1.ofReal, hu.2.ofReal⟩
      exact (this.sub hgi).norm
    refine intervalIntegral.integral_mono_ae_restrict hle hl hr ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hL] with θ hθ hmem
    have h2 := hθ hmem
    calc |u θ - max (g (θ : AddCircle (2 * Real.pi))).re L|
        = |max (u θ) L - max (g (θ : AddCircle (2 * Real.pi))).re L| := by rw [max_eq_left h2]
      _ ≤ |u θ - (g (θ : AddCircle (2 * Real.pi))).re| := abs_max_sub_max_le_abs _ _ _
      _ ≤ ‖(u θ : ℂ) - g (θ : AddCircle (2 * Real.pi))‖ := by
          rw [show u θ - (g (θ : AddCircle (2 * Real.pi))).re =
            ((u θ : ℂ) - g (θ : AddCircle (2 * Real.pi))).re by simp]
          exact Complex.abs_re_le_norm _

open Polynomial in
lemma trig_span (t : C(AddCircle (2 * Real.pi), ℂ))
    (ht : t ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))) :
    ∃ A B : ℂ[X], ∀ θ : ℝ, t (θ : AddCircle (2 * Real.pi)) =
      A.eval (Complex.exp (θ * I)) + B.eval (Complex.exp (-(θ * I))) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨k, rfl⟩ := ht
    have hk : ∀ θ : ℝ, fourier k (θ : AddCircle (2 * Real.pi)) = Complex.exp (k * θ * I) := by
      intro θ
      rw [fourier_coe_apply]
      congr 1
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp
    rcases le_or_gt 0 k with h | h
    · refine ⟨X ^ k.toNat, 0, fun θ => ?_⟩
      rw [hk]; simp only [eval_pow, eval_X, eval_zero, add_zero]
      rw [← Complex.exp_nat_mul]; congr 1
      have : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg h
      rw [this]; ring
    · refine ⟨0, X ^ k.natAbs, fun θ => ?_⟩
      rw [hk]; simp only [eval_pow, eval_X, eval_zero, zero_add]
      rw [← Complex.exp_nat_mul]; congr 1
      have : ((k.natAbs : ℕ) : ℂ) = -(k : ℂ) := by
        have h3 : ((k.natAbs : ℕ) : ℤ) = -k := by omega
        have := congrArg (fun z : ℤ => (z : ℂ)) h3
        simpa using this
      rw [this]; ring
  | zero => exact ⟨0, 0, fun θ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨A1, B1, h1⟩ := hx
    obtain ⟨A2, B2, h2⟩ := hy
    refine ⟨A1 + A2, B1 + B2, fun θ => ?_⟩
    simp only [ContinuousMap.add_apply, h1, h2, eval_add]; ring
  | smul a x _ hx =>
    obtain ⟨A, B, h⟩ := hx
    refine ⟨C a * A, C a * B, fun θ => ?_⟩
    simp only [ContinuousMap.smul_apply, h, eval_mul, eval_C, smul_eq_mul]; ring

open Polynomial in
lemma conj_eval (A : ℂ[X]) (w : ℂ) :
    starRingEnd ℂ (A.eval w) = (A.map (starRingEnd ℂ)).eval (starRingEnd ℂ w) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]
  rfl

open Polynomial in
lemma trig_approx (F : AddCircle (2 * Real.pi) → ℝ) (hF : Continuous F) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ (R : ℂ[X]) (c : ℝ), R.coeff 0 = 0 ∧ ∀ θ : ℝ,
      |F (θ : AddCircle (2 * Real.pi)) - (c + 2 * (R.eval (Complex.exp (-(θ * I)))).re)| ≤ ζ := by
  set Fc : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun x => (F x : ℂ), Complex.continuous_ofReal.comp hF⟩
    with hFc
  have hmem : Fc ∈ (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨t, ht, hd⟩ := Metric.mem_closure_iff.1 hmem ζ hζ
  obtain ⟨A, B, hAB⟩ := trig_span t ht
  have hpt : ∀ x, ‖Fc x - t x‖ < ζ := by
    intro x
    have := (ContinuousMap.dist_lt_iff hζ).1 hd x
    rwa [dist_eq_norm] at this
  set P : ℂ[X] := A.map (starRingEnd ℂ) + B with hP
  set R : ℂ[X] := C (1 / 2 : ℂ) * (P - C (P.coeff 0)) with hR
  refine ⟨R, (P.coeff 0).re, ?_, fun θ => ?_⟩
  · simp [hR, Polynomial.coeff_C_mul]
  · have h1 := hpt θ
    have hre : (t (θ : AddCircle (2 * Real.pi))).re =
        (P.eval (Complex.exp (-(θ * I)))).re := by
      rw [hAB θ]
      simp only [hP, eval_add, Complex.add_re]
      congr 1
      rw [← Complex.conj_re, conj_eval A, ← Complex.exp_conj]
      congr 3
      simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hform : (P.eval (Complex.exp (-(θ * I)))).re =
        (P.coeff 0).re + 2 * (R.eval (Complex.exp (-(θ * I)))).re := by
      simp only [hR, eval_mul, eval_C, eval_sub]
      have : (1 / 2 : ℂ) * (P.eval (Complex.exp (-(θ * I))) - P.coeff 0) =
          ((1 / 2 : ℝ) : ℂ) * (P.eval (Complex.exp (-(θ * I))) - P.coeff 0) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.sub_re]; ring
    have h2 : |F (θ : AddCircle (2 * Real.pi)) - (t (θ : AddCircle (2 * Real.pi))).re| ≤ ζ := by
      refine le_trans ?_ h1.le
      rw [show F (θ : AddCircle (2 * Real.pi)) - (t (θ : AddCircle (2 * Real.pi))).re =
        (Fc (θ : AddCircle (2 * Real.pi)) - t (θ : AddCircle (2 * Real.pi))).re by simp [hFc]]
      exact Complex.abs_re_le_norm _
    rw [hre, hform] at h2
    exact h2

open Polynomial in
lemma approx_good (u : ℝ → ℝ) (hu : IntervalIntegrable u volume 0 (2 * Real.pi)) (L : ℝ)
    (hL : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → L ≤ u θ) (η : ℝ) (hη : 0 < η) :
    ∃ (R : ℂ[X]) (c : ℝ), R.coeff 0 = 0 ∧
      (∀ θ : ℝ, L - 1 ≤ c + 2 * (R.eval (Complex.exp (-(θ * I)))).re) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        |u θ - (c + 2 * (R.eval (Complex.exp (-(θ * I)))).re)| ≤ η := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨F, hFc, hFL, hFint⟩ := approx_cont u hu L hL (η / 2) (half_pos hη)
  set ζ : ℝ := min 1 (η / (4 * Real.pi)) with hζ
  have hζ0 : 0 < ζ := lt_min one_pos (by positivity)
  obtain ⟨R, c, hR0, hRF⟩ := trig_approx F hFc ζ hζ0
  refine ⟨R, c, hR0, fun θ => ?_, ?_⟩
  · have := hRF θ
    have h2 := abs_le.1 this
    have h3 : ζ ≤ 1 := min_le_left _ _
    have := hFL (θ : AddCircle (2 * Real.pi))
    linarith [h2.1, h2.2]
  · have hgc : Continuous (fun θ : ℝ => c + 2 * (R.eval (Complex.exp (-(θ * I)))).re) := by
      have : Continuous (fun θ : ℝ => R.eval (Complex.exp (-(θ * I)))) :=
        R.continuous.comp (by fun_prop)
      fun_prop
    have hFm : Continuous (fun θ : ℝ => F (θ : AddCircle (2 * Real.pi))) :=
      hFc.comp (AddCircle.continuous_mk' _)
    have hl : IntervalIntegrable (fun θ : ℝ => |u θ - (c + 2 * (R.eval (Complex.exp (-(θ * I)))).re)|)
        volume 0 (2 * Real.pi) :=
      (hu.sub (hgc.intervalIntegrable _ _)).abs
    have hr : IntervalIntegrable (fun θ : ℝ => |u θ - F (θ : AddCircle (2 * Real.pi))| + ζ)
        volume 0 (2 * Real.pi) :=
      ((hu.sub (hFm.intervalIntegrable _ _)).abs).add intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on hle hl hr (fun θ _ => by
      have h1 := hRF θ
      calc |u θ - (c + 2 * (R.eval (Complex.exp (-(θ * I)))).re)|
          = |(u θ - F (θ : AddCircle (2 * Real.pi))) +
            (F (θ : AddCircle (2 * Real.pi)) - (c + 2 * (R.eval (Complex.exp (-(θ * I)))).re))| := by
            ring_nf
        _ ≤ |u θ - F (θ : AddCircle (2 * Real.pi))| + ζ := by
            refine (abs_add_le _ _).trans ?_
            linarith)
    rw [intervalIntegral.integral_add ((hu.sub (hFm.intervalIntegrable _ _)).abs)
      intervalIntegrable_const] at hmono
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have h4 : 2 * Real.pi * ζ ≤ η / 2 := by
      have : ζ ≤ η / (4 * Real.pi) := min_le_right _ _
      calc 2 * Real.pi * ζ ≤ 2 * Real.pi * (η / (4 * Real.pi)) := by gcongr
        _ = η / 2 := by field_simp; ring
    linarith
