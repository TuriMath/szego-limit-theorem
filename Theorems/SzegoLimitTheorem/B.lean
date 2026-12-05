import Mathlib

/-!
# Szegő limit theorem (first Szegő theorem), statement B

Formalizer B (Gauss), written blind to statement A. Elementary phrasing: the weight is a
plain function `w : ℝ → ℝ`, and everything is an interval integral over `[0, 2π]`
(no `AddCircle`, no `fourierCoeff`).

Mapping from the source quote (issue TuriMath/szego-limit-theorem#1) to the Lean:

* "c_k = (1/2π) ∫_0^{2π} w(θ) e^{−ikθ} dθ"
    ↦ `coeff w k = (1 / (2π)) * ∫ θ in 0..2π, (w θ : ℂ) * exp (-(k * θ) * I)`, `k : ℤ`.
* "T_n(w) = (c_{k−l})_{0≤k,l≤n−1}"
    ↦ `toeplitz w n : Matrix (Fin n) (Fin n) ℂ`, entry `(k, l)` is `coeff w (k - l)` (in `ℤ`).
* "are Hermitian" ↦ `w` is real valued (`w : ℝ → ℝ`); then `c_{−k} = conj c_k` automatically.
* "(1/2π) ∫_0^{2π} w(θ) dθ < ∞", "w ∈ L¹" ↦ `IntervalIntegrable w volume 0 (2π)`.
* "w ≥ 0", "w > 0" ↦ `∀ᵐ θ, θ ∈ [0, 2π] → 0 < w θ` (positive almost everywhere on `[0, 2π]`).
* (issue note) "log w is integrable" ↦ `IntervalIntegrable (fun θ ↦ Real.log (w θ)) volume 0 (2π)`.
* "exp((1/2π) ∫_0^{2π} log w(θ) dθ)" ↦ `geomMean w = Real.exp ((1/(2π)) * ∫ θ in 0..2π, log (w θ))`.
* "lim_{n→∞} (det T_n(w))^{1/n} = …" ↦ `(det T_{n+1})^(1/(n+1)) → geomMean w` in `ℂ`
    (principal complex power; `det T_n` is in fact a positive real, so this is the real root).
* "lim_{n→∞} det T_n(w) / det T_{n−1}(w) = …" ↦ `det T_{n+1} / det T_n → geomMean w` in `ℂ`
    (`n → ∞` through `n ≥ 1`; `T_0` is the empty matrix, `det T_0 = 1`).

Out of scope (per the issue): the degenerate case `∫ log w = −∞`, the general `F(λ)` Szegő
theorem, and the strong (second) Szegő theorem.
-/

open MeasureTheory Complex Filter Topology

namespace TuriMath.SzegoLimitTheorem.B

/-- The `k`-th Fourier coefficient `c_k = (1/2π) ∫_0^{2π} w(θ) e^{−ikθ} dθ`. -/
noncomputable def coeff (w : ℝ → ℝ) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (w θ : ℂ) * exp (-((k : ℂ) * θ) * I)

/-- The `n × n` Toeplitz matrix `T_n(w) = (c_{k−l})_{0 ≤ k, l ≤ n−1}`. -/
noncomputable def toeplitz (w : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun k l => coeff w ((k : ℕ) - (l : ℕ) : ℤ)

/-- The limit `exp((1/2π) ∫_0^{2π} log w(θ) dθ)`. -/
noncomputable def geomMean (w : ℝ → ℝ) : ℝ :=
  Real.exp ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (w θ))

/-- **First Szegő theorem.** For a weight `w` on `[0, 2π]` that is integrable, positive almost
everywhere, and has integrable logarithm, both `(det T_n)^{1/n}` and `det T_n / det T_{n−1}`
tend to `exp((1/2π) ∫_0^{2π} log w)`. -/
def Statement : Prop :=
  ∀ w : ℝ → ℝ,
    IntervalIntegrable w volume 0 (2 * Real.pi) →
    (∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ) →
    IntervalIntegrable (fun θ => Real.log (w θ)) volume 0 (2 * Real.pi) →
      Tendsto (fun n : ℕ => (toeplitz w (n + 1)).det ^ (((n : ℂ) + 1)⁻¹))
          atTop (𝓝 (geomMean w : ℂ)) ∧
      Tendsto (fun n : ℕ => (toeplitz w (n + 1)).det / (toeplitz w n).det)
          atTop (𝓝 (geomMean w : ℂ))

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- The constant weight `w ≡ 1` satisfies all three hypotheses. -/
example :
    IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi) ∧
    (∀ᵐ θ : ℝ, θ ∈ Set.Icc 0 (2 * Real.pi) → (0 : ℝ) < (fun _ : ℝ => (1 : ℝ)) θ) ∧
    IntervalIntegrable (fun θ : ℝ => Real.log ((fun _ : ℝ => (1 : ℝ)) θ)) volume 0
      (2 * Real.pi) := by
  refine ⟨intervalIntegrable_const, Filter.Eventually.of_forall fun _ _ => one_pos, ?_⟩
  simp

/-- A non-constant weight, `w θ = 2 + cos θ`, also satisfies all three hypotheses. -/
example :
    IntervalIntegrable (fun θ : ℝ => 2 + Real.cos θ) volume 0 (2 * Real.pi) ∧
    (∀ᵐ θ : ℝ, θ ∈ Set.Icc 0 (2 * Real.pi) → (0 : ℝ) < 2 + Real.cos θ) ∧
    IntervalIntegrable (fun θ : ℝ => Real.log (2 + Real.cos θ)) volume 0 (2 * Real.pi) := by
  refine ⟨(continuous_const.add Real.continuous_cos).intervalIntegrable _ _,
    Filter.Eventually.of_forall fun θ _ => by linarith [Real.neg_one_le_cos θ], ?_⟩
  apply Continuous.intervalIntegrable
  exact (continuous_const.add Real.continuous_cos).log fun θ => by
    show 2 + Real.cos θ ≠ 0
    linarith [Real.neg_one_le_cos θ]

/-! ## Concrete checks -/

/-- `T_0` is the empty matrix, so `det T_0 = 1` (makes the ratio at `n = 1` equal `det T_1`). -/
example (w : ℝ → ℝ) : (toeplitz w 0).det = 1 := Matrix.det_isEmpty

/-- For `w ≡ 1`: `c_0 = (1/2π) · 2π = 1`. -/
example : coeff (fun _ => 1) 0 = 1 := by
  simp [coeff]
  field_simp

/-- For `w ≡ 2`: `exp((1/2π) ∫ log 2) = exp(log 2) = 2`, so the theorem predicts the limit `2`
(indeed `T_n = 2·I`, `det T_n = 2^n`). -/
example : geomMean (fun _ => 2) = 2 := by
  simp [geomMean]
  field_simp
  exact Real.exp_log two_pos

/-- For `w ≡ 1`, `T_1 = (c_0) = (1)`, so `det T_1 = 1 = exp 0 = geomMean`. -/
example : (toeplitz (fun _ => 1) 1).det = 1 ∧ geomMean (fun _ => 1) = 1 := by
  refine ⟨?_, by simp [geomMean]⟩
  rw [Matrix.det_unique]
  simp [toeplitz, coeff]
  field_simp

/-- For `w ≡ 1` and `k ≠ 0`: `c_k = (1/2π) ∫_0^{2π} e^{−ikθ} dθ = 0`. -/
theorem coeff_one_of_ne_zero (k : ℤ) (hk : k ≠ 0) : coeff (fun _ => 1) k = 0 := by
  simp only [coeff, ofReal_one, one_mul]
  have hc : (-(k : ℂ) * I) ≠ 0 := by simp [hk]
  have h := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) hc
  have e : ∀ θ : ℝ, exp (-((k : ℂ) * θ) * I) = exp (-(k : ℂ) * I * θ) := fun θ => by ring_nf
  simp_rw [e, h]
  have h1 : exp (-(k : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨-k, by push_cast; ring⟩
  rw [h1]; simp

/-- For `w ≡ 1`: `T_2 = [[1, 0], [0, 1]]`, so `det T_2 = 1 = 1^2`, matching the limit `1`. -/
example : (toeplitz (fun _ => 1) 2).det = 1 := by
  have h0 : coeff (fun _ => 1) 0 = 1 := by simp [coeff]; field_simp
  rw [Matrix.det_fin_two]
  simp [toeplitz, h0, coeff_one_of_ne_zero]

end TuriMath.SzegoLimitTheorem.B
