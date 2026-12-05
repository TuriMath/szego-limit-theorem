import Mathlib

open Matrix
open scoped ComplexOrder Matrix

namespace TuriMath.SzegoLimitTheorem.Schur

variable {n : ℕ}

lemma adj_last (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    A.adjugate (Fin.last n) (Fin.last n) = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_last]

lemma det_real {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (h : M.PosDef) :
    0 < M.det.re ∧ M.det = ((M.det.re : ℝ) : ℂ) := by
  have h0 := h.det_pos
  rw [Complex.pos_iff] at h0
  refine ⟨h0.1, ?_⟩
  apply Complex.ext <;> simp [h0.2.symm]

/-- Minimum of the quadratic form over vectors with last coordinate `1`. -/
theorem schur_min (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : A.PosDef)
    (hA' : (A.submatrix Fin.castSucc Fin.castSucc).PosDef) :
    (∀ x : Fin (n + 1) → ℂ, x (Fin.last n) = 1 →
      A.det.re / (A.submatrix Fin.castSucc Fin.castSucc).det.re ≤ (star x ⬝ᵥ (A *ᵥ x)).re) ∧
    ∃ x : Fin (n + 1) → ℂ, x (Fin.last n) = 1 ∧
      star x ⬝ᵥ (A *ᵥ x) =
        ((A.det.re / (A.submatrix Fin.castSucc Fin.castSucc).det.re : ℝ) : ℂ) := by
  obtain ⟨hdr, hd⟩ := det_real hA
  obtain ⟨hd'r, hd'⟩ := det_real hA'
  set l := Fin.last n with hl
  set dr := A.det.re with hdr_def
  set d'r := (A.submatrix Fin.castSucc Fin.castSucc).det.re with hd'r_def
  have hunit : IsUnit A.det := by
    rw [hd]; exact (Complex.ofReal_ne_zero.2 hdr.ne').isUnit
  set e : Fin (n + 1) → ℂ := Pi.single l 1 with he
  set z : Fin (n + 1) → ℂ := A⁻¹ *ᵥ e with hz
  have hAz : A *ᵥ z = e := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hzl : z l = ((d'r / dr : ℝ) : ℂ) := by
    rw [hz, he, Matrix.mulVec_single_one]
    simp only [Matrix.col_apply]
    rw [Matrix.inv_def, Matrix.smul_apply, adj_last, Ring.inverse_eq_inv', hd, hd']
    push_cast
    simp [div_eq_inv_mul]
  have hherm : Aᴴ = A := hA.isHermitian
  have h1 : ∀ x : Fin (n + 1) → ℂ, star x ⬝ᵥ (A *ᵥ z) = star (x l) := by
    intro x; rw [hAz, he, dotProduct_single]; simp
  have h2 : ∀ x : Fin (n + 1) → ℂ, star z ⬝ᵥ (A *ᵥ x) = x l := by
    intro x
    rw [Matrix.dotProduct_mulVec]
    have : star z ᵥ* A = star e := by
      have := Matrix.star_mulVec A z
      rw [hherm, hAz] at this
      exact this.symm
    rw [this, he]
    have : star (Pi.single l (1 : ℂ) : Fin (n + 1) → ℂ) = Pi.single l 1 := by
      ext i; by_cases h : i = l <;> simp [h, Pi.single_apply]
    rw [this, single_dotProduct]; simp
  have h3 : star z ⬝ᵥ (A *ᵥ z) = star (z l) := by rw [h1]
  set t : ℝ := dr / d'r with ht
  have htz : (t : ℂ) * z l = 1 := by
    rw [hzl, ht]; push_cast
    field_simp
  have key : ∀ x : Fin (n + 1) → ℂ, x l = 1 →
      star (x - (t : ℂ) • z) ⬝ᵥ (A *ᵥ (x - (t : ℂ) • z)) =
        star x ⬝ᵥ (A *ᵥ x) - (t : ℂ) := by
    intro x hx
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, Matrix.mulVec_sub,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, h1, h2, h3, hx, smul_eq_mul]
    simp only [Complex.star_def, map_one, hzl, Complex.conj_ofReal, mul_one]
    have h4 : (t : ℂ) * ((d'r / dr : ℝ) : ℂ) = 1 := by rw [← hzl]; exact htz
    rw [h4]; ring
  refine ⟨fun x hx => ?_, (t : ℂ) • z, ?_, ?_⟩
  · have h0 := hA.posSemidef.dotProduct_mulVec_nonneg (x - (t : ℂ) • z)
    rw [key x hx, Complex.nonneg_iff] at h0
    have := h0.1
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  · simp [htz]
  · simp only [star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, h3, smul_eq_mul,
      hzl, Complex.star_def, Complex.conj_ofReal]
    have h4 : (t : ℂ) * ((d'r / dr : ℝ) : ℂ) = 1 := by rw [← hzl]; exact htz
    have : (t : ℂ) = ((dr / d'r : ℝ) : ℂ) := rfl
    calc (t : ℂ) * ((t : ℂ) * ((d'r / dr : ℝ) : ℂ)) = t := by rw [h4]; ring
      _ = _ := by rw [this]

end TuriMath.SzegoLimitTheorem.Schur
