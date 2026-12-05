import Theorems.SzegoLimitTheorem.Upper2
import Theorems.SzegoLimitTheorem.Schur

open MeasureTheory Complex Filter Topology
open scoped Matrix ComplexOrder

namespace TuriMath.SzegoLimitTheorem.Proof

open TuriMath.SzegoLimitTheorem.Equiv TuriMath.SzegoLimitTheorem.Lower
  TuriMath.SzegoLimitTheorem.Upper2 TuriMath.SzegoLimitTheorem.Schur

/-- The quadratic form `(1/2π) ∫ w |trig x|²`. -/
noncomputable def Fq (w : ℝ → ℝ) {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ)

lemma sub_toeplitz (w : ℝ → ℝ) (n : ℕ) :
    (B.toeplitz w (n + 1)).submatrix Fin.castSucc Fin.castSucc = B.toeplitz w n := by
  ext i j; simp [B.toeplitz]

/-- Shifting coefficients multiplies the trig polynomial by `e^{iθ}`. -/
lemma trig_shift {n : ℕ} (x : Fin (n + 1) → ℂ) :
    ∃ y : Fin (n + 2) → ℂ, y (Fin.last (n + 1)) = x (Fin.last n) ∧
      ∀ θ, Complex.normSq (trig y θ) = Complex.normSq (trig x θ) := by
  refine ⟨Fin.cons 0 x, by simp [Fin.cons_last], fun θ => ?_⟩
  have : trig (Fin.cons 0 x : Fin (n + 2) → ℂ) θ = Complex.exp (θ * I) * trig x θ := by
    unfold trig
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (((l : ℕ) + 1 : ℕ) : ℂ) * θ * I = θ * I + (l : ℕ) * θ * I by push_cast; ring,
      Complex.exp_add]; ring
  rw [this, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _)]
  simp


section main

variable (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
  (hpos : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ)
  (hlog : IntervalIntegrable (fun θ => Real.log (w θ)) volume 0 (2 * Real.pi))

/-- Real parts of the Toeplitz determinants and their successive ratios. -/
noncomputable def D (w : ℝ → ℝ) (n : ℕ) : ℝ := (B.toeplitz w n).det.re
noncomputable def S (w : ℝ → ℝ) (n : ℕ) : ℝ := D w (n + 1) / D w n

include hw hpos in
lemma D_pos (n : ℕ) : 0 < D w n := (Equiv.det_real (posdef w hw hpos n)).1

include hw hpos in
lemma S_spec (n : ℕ) :
    (∀ x : Fin (n + 1) → ℂ, x (Fin.last n) = 1 → S w n ≤ Fq w x) ∧
    ∃ x : Fin (n + 1) → ℂ, x (Fin.last n) = 1 ∧ Fq w x = S w n := by
  have h := schur_min (B.toeplitz w (n + 1)) (posdef w hw hpos _)
    (by rw [sub_toeplitz]; exact posdef w hw hpos _)
  rw [sub_toeplitz] at h
  obtain ⟨h1, x0, hx0, h2⟩ := h
  have hq : ∀ x : Fin (n + 1) → ℂ, star x ⬝ᵥ (B.toeplitz w (n + 1) *ᵥ x) = ((Fq w x : ℝ) : ℂ) := by
    intro x; exact quad_form w hw x
  refine ⟨fun x hx => ?_, x0, hx0, ?_⟩
  · have := h1 x hx
    rw [hq x] at this
    simpa [S, D] using this
  · rw [hq x0] at h2
    have := Complex.ofReal_injective h2
    simpa [S, D] using this

include hw hpos hlog in
lemma S_ge (n : ℕ) : B.geomMean w ≤ S w n := by
  obtain ⟨_, x0, hx0, h⟩ := S_spec w hw hpos n
  rw [← h]
  exact lower_bound w hw hpos hlog x0 hx0

include hw hpos in
lemma S_anti (n : ℕ) : S w (n + 1) ≤ S w n := by
  obtain ⟨_, x0, hx0, h⟩ := S_spec w hw hpos n
  obtain ⟨y, hy, hn⟩ := trig_shift x0
  have := (S_spec w hw hpos (n + 1)).1 y (by rw [hy, hx0])
  rw [← h]
  convert this using 1
  simp only [Fq, hn]

include hw hpos hlog in
lemma S_tendsto : Tendsto (S w) atTop (𝓝 (B.geomMean w)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (S_ge w hw hpos hlog n),
    fun a ha => ?_⟩
  obtain ⟨N, x, hx, hle⟩ := upper_bound w hw hpos hlog (δ := (a - B.geomMean w) / 2) (by linarith)
  have h1 := (S_spec w hw hpos N).1 x hx
  have h2 : S w N < a := by
    have : Fq w x ≤ B.geomMean w + (a - B.geomMean w) / 2 := hle
    linarith
  filter_upwards [eventually_ge_atTop N] with n hn
  exact lt_of_le_of_lt (antitone_nat_of_succ_le (S_anti w hw hpos) hn) h2

include hw hpos in
lemma D_succ (n : ℕ) : D w (n + 1) = S w n * D w n := by
  have := (D_pos w hw hpos n).ne'
  simp only [S]; field_simp

include hw hpos in
lemma D_prod (n : ℕ) : D w n = ∏ k ∈ Finset.range n, S w k := by
  induction n with
  | zero => simp [D]
  | succ n ih => rw [D_succ w hw hpos, ih, Finset.prod_range_succ, mul_comm]

end main

theorem main_aux : A.Statement := by
  intro w hwA hposA hlogA
  have hw := (hyp1 w).1 hwA
  have hpos := (hyp2 w).1 hposA
  have hlog := (hyp1 _).1 hlogA
  have hT := S_tendsto w hw hpos hlog
  have hGpos : 0 < B.geomMean w := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · -- n-th roots
    simp_rw [toeplitz_eq]
    show Tendsto (fun n : ℕ => (D w n) ^ ((1 : ℝ) / n)) atTop (𝓝 (A.geomMean w))
    have hlogS : Tendsto (fun k => Real.log (S w k)) atTop (𝓝 (Real.log (B.geomMean w))) :=
      (Real.continuousAt_log hGpos.ne').tendsto.comp hT
    have hces := hlogS.cesaro
    have hexp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Real.log (S w k)))
        atTop (𝓝 (Real.exp (Real.log (B.geomMean w)))) :=
      (Real.continuous_exp.tendsto _).comp hces
    rw [Real.exp_log hGpos] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hSpos : ∀ k, 0 < S w k := fun k =>
      div_pos (D_pos w hw hpos _) (D_pos w hw hpos _)
    rw [D_prod w hw hpos n, Real.rpow_def_of_pos (Finset.prod_pos fun k _ => hSpos k),
      Real.log_prod (fun k _ => (hSpos k).ne')]
    congr 1; rw [one_div]; ring
  · simp_rw [toeplitz_eq]
    have : ∀ n, (B.toeplitz w (n + 1)).det / (B.toeplitz w n).det = ((S w n : ℝ) : ℂ) := by
      intro n
      rw [(Equiv.det_real (posdef w hw hpos (n + 1))).2, (Equiv.det_real (posdef w hw hpos n)).2]
      have := (D_pos w hw hpos n).ne'
      simp only [S, D, Complex.ofReal_div]

    simp_rw [this, geomMean_eq]
    exact (Complex.continuous_ofReal.tendsto _).comp hT

end TuriMath.SzegoLimitTheorem.Proof

namespace TuriMath.SzegoLimitTheorem

/-- **First Szegő theorem**: the statement `A.Statement` is true. -/
theorem main : TuriMath.SzegoLimitTheorem.A.Statement :=
  TuriMath.SzegoLimitTheorem.Proof.main_aux

end TuriMath.SzegoLimitTheorem
