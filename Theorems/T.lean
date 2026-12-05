import Mathlib
open Filter Topology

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
