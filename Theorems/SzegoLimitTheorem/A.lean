import Mathlib

/-!
# Szegő limit theorem (first Szegő theorem): statement A

Formalizer A (Noether). Source: Wikipedia, "Szegő limit theorems", sections "Notation" and
"First Szegő theorem"; G. Szegő, Math. Ann. 76 (1915) 490–503. Scope per issue
TuriMath/szego-limit-theorem#1: real weight `w > 0` a.e. on `[0, 2π]`, `w ∈ L¹`, `log w ∈ L¹`.
-/

namespace TuriMath.SzegoLimitTheorem.A

open MeasureTheory Filter Topology

/-- The Fourier coefficients of `w` on `[0, 2π]`, via Mathlib's `fourierCoeffOn`:
`c k = (1/2π) ∫_0^{2π} w(θ) e^{-ikθ} dθ` (see `coeff_eq` below). -/
noncomputable def coeff (w : ℝ → ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun θ => (w θ : ℂ)) k

/-- The `n × n` Toeplitz matrix `T_n(w) = (c_{k-l})_{0 ≤ k,l ≤ n-1}`. -/
noncomputable def toeplitz (w : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun k l => coeff w ((k : ℤ) - (l : ℤ))

/-- The geometric mean `G = exp((1/2π) ∫_0^{2π} log w(θ) dθ)`. -/
noncomputable def geomMean (w : ℝ → ℝ) : ℝ :=
  Real.exp ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (w θ))

/-- **First Szegő theorem.**

Mapping from the source quote to Lean, one line each:
* "`w`", a real weight on `θ ∈ [0, 2π]` → `w : ℝ → ℝ`; only its values on `[0, 2π]` matter.
* "`w ∈ L¹`" / "(1): `(1/2π) ∫_0^{2π} w(θ) dθ < ∞`" → `IntegrableOn w (Set.Icc 0 (2π))`
  (this also gives measurability).
* "`w > 0`" (and `w ≥ 0`) → `∀ᵐ θ ∂(volume restricted to [0, 2π]), 0 < w θ`.
* `log w` integrable (issue notes: Szegő's setting, RHS of (2) finite) →
  `IntegrableOn (fun θ => Real.log (w θ)) (Set.Icc 0 (2π))`.
* "`c_k = (1/2π) ∫_0^{2π} w(θ) e^{−ikθ} dθ`", `k ∈ ℤ` → `coeff w k` (complex; `coeff_eq`).
* "`T_n(w) = (c_{k−l})_{0≤k,l≤n−1}`" → `toeplitz w n : Matrix (Fin n) (Fin n) ℂ`.
* "`det T_n(w)`" → `(toeplitz w n).det : ℂ`; it is a positive real, so for the real `n`-th root
  we take its real part (`T_0` is the empty matrix, determinant `1`).
* "`lim_{n→∞} (det T_n(w))^{1/n} = exp((1/2π) ∫ log w)`" →
  `Tendsto (fun n => (det T_n).re ^ (1/n)) atTop (𝓝 (geomMean w))`.
* "`lim_{n→∞} det T_n(w) / det T_{n−1}(w) = exp((1/2π) ∫ log w)`" →
  `Tendsto (fun n => det T_{n+1} / det T_n) atTop (𝓝 (geomMean w : ℂ))`, i.e. through
  `n + 1 ≥ 1`, as a quotient of complex numbers.
-/
def Statement : Prop :=
  ∀ w : ℝ → ℝ,
    IntegrableOn w (Set.Icc 0 (2 * Real.pi)) →
    (∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * Real.pi))), 0 < w θ) →
    IntegrableOn (fun θ => Real.log (w θ)) (Set.Icc 0 (2 * Real.pi)) →
      Tendsto (fun n : ℕ => ((toeplitz w n).det.re) ^ ((1 : ℝ) / n)) atTop
          (𝓝 (geomMean w)) ∧
      Tendsto (fun n : ℕ => (toeplitz w (n + 1)).det / (toeplitz w n).det) atTop
          (𝓝 (geomMean w : ℂ))

/-! ## Sanity section -/

/-- `coeff` is the source's formula `c_k = (1/2π) ∫_0^{2π} w(θ) e^{−ikθ} dθ`. -/
theorem coeff_eq (w : ℝ → ℝ) (k : ℤ) :
    coeff w k = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (w θ : ℂ) * Complex.exp (-(Complex.I * k * θ)) := by
  rw [coeff, fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [fourier_coe_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- The three hypotheses can hold at once: the constant weight `w = 1`. -/
example :
    IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 (2 * Real.pi)) ∧
    (∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * Real.pi))), 0 < (fun _ : ℝ => (1 : ℝ)) θ) ∧
    IntegrableOn (fun θ => Real.log ((fun _ : ℝ => (1 : ℝ)) θ)) (Set.Icc 0 (2 * Real.pi)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_const.integrableOn_Icc
  · exact Eventually.of_forall fun _ => one_pos
  · simp

end TuriMath.SzegoLimitTheorem.A
