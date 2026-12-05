import Theorems.SzegoLimitTheorem.Lower
open MeasureTheory Complex Filter Topology Polynomial
open TuriMath.SzegoLimitTheorem.Equiv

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
