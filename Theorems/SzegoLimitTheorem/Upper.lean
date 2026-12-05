import Theorems.SzegoLimitTheorem.Lower

open MeasureTheory Complex Filter Topology Polynomial
open TuriMath.SzegoLimitTheorem.Equiv

namespace TuriMath.SzegoLimitTheorem.Upper

noncomputable section


lemma exp_tail (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∀ τ > 0, ∃ J : ℕ, 1 ≤ J ∧ ∀ r : ℂ, ‖r‖ ≤ ρ →
      ‖Complex.exp (-r) - ∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ)‖ ≤ τ := by
  intro τ hτ
  have hs : Summable (fun j : ℕ => ρ ^ j / (j.factorial : ℝ)) := Real.summable_pow_div_factorial ρ
  have ht := tendsto_sum_nat_add (fun j : ℕ => ρ ^ j / (j.factorial : ℝ))
  obtain ⟨J, hJ, hJ1⟩ := ((ht.eventually (gt_mem_nhds hτ)).and (eventually_ge_atTop 1)).exists
  refine ⟨J, hJ1, fun r hr => ?_⟩
  have hbd : ∀ j : ℕ, ‖(-r) ^ j / (j.factorial : ℂ)‖ ≤ ρ ^ j / (j.factorial : ℝ) := by
    intro j
    rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    gcongr
  have hsum : HasSum (fun j : ℕ => (-r) ^ j / (j.factorial : ℂ)) (Complex.exp (-r)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (-r)
  have hsC : Summable (fun j : ℕ => (-r) ^ j / (j.factorial : ℂ)) := hsum.summable
  have h1 := hsC.sum_add_tsum_nat_add J
  rw [hsum.tsum_eq] at h1
  have h2 : Complex.exp (-r) - ∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ) =
      ∑' k, (-r) ^ (k + J) / ((k + J).factorial : ℂ) := by
    rw [← h1]; ring
  rw [h2]
  have hsn : Summable (fun k : ℕ => ρ ^ (k + J) / ((k + J).factorial : ℝ)) :=
    (summable_nat_add_iff J).2 hs
  have hsN : Summable (fun k : ℕ => ‖(-r) ^ (k + J) / ((k + J).factorial : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbd (k + J)) hsn
  calc ‖∑' k, (-r) ^ (k + J) / ((k + J).factorial : ℂ)‖
      ≤ ∑' k, ‖(-r) ^ (k + J) / ((k + J).factorial : ℂ)‖ := norm_tsum_le_tsum_norm hsN
    _ ≤ ∑' k, ρ ^ (k + J) / ((k + J).factorial : ℝ) :=
        Summable.tsum_le_tsum (fun k => hbd (k + J)) hsN hsn
    _ ≤ τ := hJ.le

lemma exp_rel (ρ : ℝ) (hρ : 0 ≤ ρ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ r : ℂ, ‖r‖ ≤ ρ →
      ‖∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ)‖ ^ 2 ≤ (1 + κ) * ‖Complex.exp (-r)‖ ^ 2 := by
  set s : ℝ := min 1 (κ / 3) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ κ / 3 := min_le_right _ _
  obtain ⟨J, hJ1, hJ⟩ := exp_tail ρ hρ (s * Real.exp (-ρ)) (by positivity)
  refine ⟨J, hJ1, fun r hr => ?_⟩
  have h1 := hJ r hr
  have hlow : Real.exp (-ρ) ≤ ‖Complex.exp (-r)‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    simp only [Complex.neg_re]
    have := Complex.re_le_norm r
    linarith
  have h2 : ‖∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ)‖ ≤ (1 + s) * ‖Complex.exp (-r)‖ := by
    have := norm_sub_norm_le (Complex.exp (-r)) (∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ))
    have h3 := norm_sub_rev (Complex.exp (-r)) (∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ))
    have h4 : s * Real.exp (-ρ) ≤ s * ‖Complex.exp (-r)‖ := by gcongr
    have h5 := norm_le_insert' (∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ)) (Complex.exp (-r))
    nlinarith [norm_nonneg (Complex.exp (-r)), norm_nonneg (∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ))]
  calc ‖∑ j ∈ Finset.range J, (-r) ^ j / (j.factorial : ℂ)‖ ^ 2
      ≤ ((1 + s) * ‖Complex.exp (-r)‖) ^ 2 := by gcongr
    _ = (1 + s) ^ 2 * ‖Complex.exp (-r)‖ ^ 2 := by ring
    _ ≤ (1 + κ) * ‖Complex.exp (-r)‖ ^ 2 := by
        gcongr; nlinarith


lemma rev_trig (Q : ℂ[X]) (N : ℕ) (hQ : Q.natDegree ≤ N) :
    ∃ x : Fin (N + 1) → ℂ, x (Fin.last N) = Q.coeff 0 ∧
      ∀ θ : ℝ, Complex.normSq (trig x θ) = Complex.normSq (Q.eval (Complex.exp (-(θ * I)))) := by
  refine ⟨fun l => Q.coeff (N - l), by simp, fun θ => ?_⟩
  have key : trig (fun l : Fin (N + 1) => Q.coeff (N - l)) θ =
      Complex.exp (N * θ * I) * Q.eval (Complex.exp (-(θ * I))) := by
    unfold trig
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun l => Q.coeff (N - l) * Complex.exp ((l : ℂ) * θ * I)),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < N + 1 := Finset.mem_range.1 hk
    have e1 : N + 1 - 1 - k = N - k := by omega
    have e2 : N - (N - k) = k := by omega
    rw [e1, e2, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    have : ((N - k : ℕ) : ℂ) = (N : ℂ) - k := by rw [Nat.cast_sub (by omega)]
    rw [this]; ring
  rw [key, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _)]
  have : ‖Complex.exp (N * θ * I)‖ = 1 := by
    rw [show (N : ℂ) * θ * I = ((N * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this]; simp

lemma exp_poly (R : ℂ[X]) (hR0 : R.coeff 0 = 0) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ (N : ℕ) (x : Fin (N + 1) → ℂ), x (Fin.last N) = 1 ∧ ∀ θ : ℝ,
      Complex.normSq (trig x θ) =
        ‖∑ j ∈ Finset.range J, (-(R.eval (Complex.exp (-(θ * I))))) ^ j / (j.factorial : ℂ)‖ ^ 2 := by
  set Q : ℂ[X] := ∑ j ∈ Finset.range J, C (1 / (j.factorial : ℂ)) * (-R) ^ j with hQ
  have hQ0 : Q.coeff 0 = 1 := by
    rw [hQ, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero]
      simp [Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hR0, zero_pow hj]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  obtain ⟨x, hx, hn⟩ := rev_trig Q Q.natDegree le_rfl
  refine ⟨Q.natDegree, x, by rw [hx, hQ0], fun θ => ?_⟩
  rw [hn, Complex.normSq_eq_norm_sq]
  congr 2
  rw [hQ, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.eval_pow, div_eq_inv_mul]

lemma poly_bound (R : ℂ[X]) (hR0 : R.coeff 0 = 0) (κ : ℝ) (hκ : 0 < κ) :
    ∃ (N : ℕ) (x : Fin (N + 1) → ℂ), x (Fin.last N) = 1 ∧ ∀ θ : ℝ,
      Complex.normSq (trig x θ) ≤
        (1 + κ) * Real.exp (-(2 * (R.eval (Complex.exp (-(θ * I)))).re)) := by
  set ρ : ℝ := ∑ k ∈ Finset.range (R.natDegree + 1), ‖R.coeff k‖ with hρ
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound : ∀ θ : ℝ, ‖R.eval (Complex.exp (-(θ * I)))‖ ≤ ρ := by
    intro θ
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
    have : ‖Complex.exp (-(θ * I))‖ = 1 := by
      rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [this]; simp
  obtain ⟨J, hJ1, hJ⟩ := exp_rel ρ hρ0 κ hκ
  obtain ⟨N, x, hx, hn⟩ := exp_poly R hR0 J hJ1
  refine ⟨N, x, hx, fun θ => ?_⟩
  rw [hn]
  refine (hJ _ (hbound θ)).trans ?_
  apply le_of_eq
  congr 1
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1; simp


instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

lemma approx_cont (u : ℝ → ℝ) (hu : IntervalIntegrable u volume 0 (2 * Real.pi)) (L : ℝ)
    (hL : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → L ≤ u θ) (η : ℝ) (hη : 0 < η) :
    ∃ F : AddCircle (2 * Real.pi) → ℝ, Continuous F ∧ (∀ x, L ≤ F x) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), |u θ - F (θ : AddCircle (2 * Real.pi))| ≤ η := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have huI : IntegrableOn u (Set.Ioc 0 (2 * Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hu
  have hmem : MemLp (fun θ : ℝ => (u θ : ℂ)) 1 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) := by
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

lemma conj_eval (A : ℂ[X]) (w : ℂ) :
    starRingEnd ℂ (A.eval w) = (A.map (starRingEnd ℂ)).eval (starRingEnd ℂ w) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]
  rfl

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


lemma mean_zero (R : ℂ[X]) (hR0 : R.coeff 0 = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (R.eval (Complex.exp (-(θ * I)))).re = 0 := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcont : Continuous (fun θ : ℝ => R.eval (Complex.exp (-(θ * I)))) :=
    R.continuous.comp (by fun_prop)
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), R.eval (Complex.exp (-(θ * I))) = 0 := by
    have e : ∀ θ : ℝ, R.eval (Complex.exp (-(θ * I))) =
        ∑ k ∈ Finset.range (R.natDegree + 1),
          R.coeff k * Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * θ * I) := by
      intro θ
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
    simp_rw [e]
    rw [ii_sum _ _ (fun k _ => by apply Continuous.intervalIntegrable; fun_prop)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, orth]
    by_cases hk : k = 0
    · subst hk; simp [hR0]
    · have : (-(k : ℤ)) ≠ 0 := by omega
      simp [this]
  simp only [intervalIntegral.integral_of_le hle] at h1 ⊢
  rw [show (fun θ : ℝ => (R.eval (Complex.exp (-(θ * I)))).re) =
      fun θ : ℝ => Complex.reCLM (R.eval (Complex.exp (-(θ * I)))) from rfl,
    Complex.reCLM.integral_comp_comm (hcont.integrableOn_Ioc), h1]
  simp


theorem upper_bound (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
    (hpos : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ)
    (hlog : IntervalIntegrable (fun θ => Real.log (w θ)) volume 0 (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x (Fin.last n) = 1 ∧
      1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) ≤
        B.geomMean w + δ := by
  sorry

end

end TuriMath.SzegoLimitTheorem.Upper
