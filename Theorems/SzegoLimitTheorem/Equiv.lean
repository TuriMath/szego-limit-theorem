import Theorems.SzegoLimitTheorem.A
import Theorems.SzegoLimitTheorem.B

open MeasureTheory Complex Filter Topology
open scoped ComplexOrder Matrix

namespace TuriMath.SzegoLimitTheorem.Equiv

/-- Orthogonality of exponentials on `[0, 2π]`. -/
lemma orth (j : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), exp ((j : ℂ) * θ * I) = if j = 0 then 2 * Real.pi else 0 := by
  by_cases hj : j = 0
  · subst hj; simp
  · have hc : ((j : ℂ) * I) ≠ 0 := by simp [hj]
    have h := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) hc
    have e : ∀ θ : ℝ, exp ((j : ℂ) * θ * I) = exp ((j : ℂ) * I * θ) := fun θ => by ring_nf
    simp_rw [e, h]
    have h1 : exp ((j : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨j, by push_cast; ring⟩
    rw [h1]; simp [hj]


lemma star_coeff (w : ℝ → ℝ) (k : ℤ) : star (B.coeff w k) = B.coeff w (-k) := by
  unfold B.coeff
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hc : ∀ f : ℝ → ℂ, star (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), star (f θ) := fun f => by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    have := integral_conj (𝕜 := ℂ) (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi))) (f := f)
    simpa [Complex.star_def] using this.symm
  rw [star_mul', hc]
  have h1 : star (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) := by
    simp [Complex.star_def]
  rw [h1]
  refine congrArg _ (intervalIntegral.integral_congr fun θ _ => ?_)
  have e : star (cexp (-((k : ℂ) * θ) * I)) = cexp (-(((-k : ℤ) : ℂ) * θ) * I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    push_cast; ring_nf
  rw [star_mul', e]
  simp [Complex.star_def]

lemma herm (w : ℝ → ℝ) (n : ℕ) : (B.toeplitz w n).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, B.toeplitz, star_coeff]
  congr 1
  push_cast; ring


lemma ii_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ S, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ S, f i θ =
      ∑ i ∈ S, ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp only [intervalIntegral.integral_of_le hle]
  exact integral_finsetSum S fun i hi => ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (h i hi))

/-- The trigonometric polynomial `∑ x_l e^{ilθ}`. -/
noncomputable def trig {n : ℕ} (x : Fin n → ℂ) (θ : ℝ) : ℂ :=
  ∑ l : Fin n, x l * exp (((l : ℕ) : ℂ) * θ * I)

lemma trig_continuous {n : ℕ} (x : Fin n → ℂ) : Continuous (trig x) := by
  unfold trig; fun_prop

lemma quad_form (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
    {n : ℕ} (x : Fin n → ℂ) :
    star x ⬝ᵥ (B.toeplitz w n *ᵥ x) =
      ((1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) : ℝ) : ℂ) := by
  set term : Fin n → Fin n → ℝ → ℂ := fun k l θ =>
    (w θ : ℂ) * (star (x k) * x l * exp (-((((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) * (θ : ℂ)) * I))
    with hterm
  have hint : ∀ k l, IntervalIntegrable (term k l) volume 0 (2 * Real.pi) := by
    intro k l
    have : IntervalIntegrable (fun θ : ℝ => (w θ : ℂ)) volume 0 (2 * Real.pi) := ⟨hw.1.ofReal, hw.2.ofReal⟩
    refine this.mul_continuousOn ?_
    fun_prop
  have h1 : ∀ k l, star (x k) * (B.toeplitz w n k l * x l) =
      (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), term k l θ := by
    intro k l
    simp only [B.toeplitz, B.coeff, hterm]
    have : (fun θ : ℝ => (w θ : ℂ) * (star (x k) * x l *
        exp (-((((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) * (θ : ℂ)) * I))) = fun θ =>
        (star (x k) * x l) * ((w θ : ℂ) * exp (-((((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) * (θ : ℂ)) * I)) := by
      funext θ; ring
    rw [this, intervalIntegral.integral_const_mul]
    ring
  have h2 : ∀ θ, ∑ k, ∑ l, term k l θ = ((w θ * Complex.normSq (trig x θ) : ℝ) : ℂ) := by
    intro θ
    have hconj : (starRingEnd ℂ) (trig x θ) =
        ∑ k : Fin n, star (x k) * exp (-(((k : ℕ) : ℂ) * θ) * I) := by
      unfold trig
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_natCast]
      simp [Complex.star_def]
    have hn : ((Complex.normSq (trig x θ) : ℝ) : ℂ) =
        (∑ k : Fin n, star (x k) * exp (-(((k : ℕ) : ℂ) * θ) * I)) * trig x θ := by
      rw [Complex.normSq_eq_conj_mul_self, hconj]
    push_cast
    rw [hn]
    unfold trig
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hterm]
    have : exp (-(((k : ℕ) : ℂ) * θ) * I) * exp (((l : ℕ) : ℂ) * θ * I) =
        exp (-((((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) : ℤ) * (θ : ℂ)) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← this]; ring
  have hsum : star x ⬝ᵥ (B.toeplitz w n *ᵥ x) =
      (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k, ∑ l, term k l θ := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [ii_sum _ _ (fun k _ => ?_)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ii_sum _ _ (fun l _ => hint k l), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← h1]
    · have := IntervalIntegrable.sum Finset.univ (fun l _ => hint k l)
      convert this using 1; funext θ; simp [Finset.sum_apply]
  rw [hsum]
  simp_rw [h2]
  rw [intervalIntegral.integral_ofReal]
  push_cast; rfl


lemma trig_proj {n : ℕ} (x : Fin n → ℂ) (m : Fin n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), trig x θ * exp (-(((m : ℕ) : ℂ) * θ) * I) =
      2 * Real.pi * x m := by
  have e : ∀ θ : ℝ, trig x θ * exp (-(((m : ℕ) : ℂ) * θ) * I) =
      ∑ l : Fin n, x l * exp ((((((l : ℕ) : ℤ) - ((m : ℕ) : ℤ) : ℤ) : ℂ)) * θ * I) := by
    intro θ
    unfold trig
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [e]
  rw [ii_sum _ _ (fun l _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  have : ∀ l : Fin n, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      x l * exp ((((((l : ℕ) : ℤ) - ((m : ℕ) : ℤ) : ℤ) : ℂ)) * θ * I) =
      if l = m then 2 * Real.pi * x m else 0 := by
    intro l
    rw [intervalIntegral.integral_const_mul, orth]
    by_cases h : l = m
    · subst h; simp [mul_comm]
    · have : ((l : ℕ) : ℤ) - ((m : ℕ) : ℤ) ≠ 0 := by
        intro h'; apply h; apply Fin.ext; omega
      simp [this, h]
  simp_rw [this]
  simp

lemma posdef (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
    (hpos : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ) (n : ℕ) :
    (B.toeplitz w n).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨herm w n, fun x hx => ?_⟩
  rw [quad_form w hw x, Complex.zero_lt_real]
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set g : ℝ → ℝ := fun θ => w θ * Complex.normSq (trig x θ) with hg
  have hgi : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    refine hw.mul_continuousOn ?_
    exact (Complex.continuous_normSq.comp (trig_continuous x)).continuousOn
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] g := by
    have h1 : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), 0 < w θ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hpos] with θ hθ hmem using hθ ⟨hmem.1.le, hmem.2⟩
    filter_upwards [h1] with θ hθ
    exact mul_nonneg hθ.le (Complex.normSq_nonneg _)
  have hnn' : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi) ∪ Set.Ioc (2 * Real.pi) 0)] g := by
    simpa [Set.Ioc_eq_empty hle.not_gt] using hnn
  have hI : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ :=
    by rw [intervalIntegral.integral_of_le hle]; exact integral_nonneg_of_ae hnn
  have hpos' : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    refine lt_of_le_of_ne hI fun h0 => hx ?_
    have hz := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn' hgi).1 h0.symm
    have hz' : g =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] 0 := by
      simpa [Set.Ioc_eq_empty hle.not_gt] using hz
    have hw' : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), 0 < w θ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hpos] with θ hθ hmem using hθ ⟨hmem.1.le, hmem.2⟩
    have ht : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), trig x θ = 0 := by
      filter_upwards [hz', hw'] with θ h1 h2
      have : w θ * Complex.normSq (trig x θ) = 0 := h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h2.ne'
      · exact Complex.normSq_eq_zero.1 h
    funext m
    have := trig_proj x m
    have h0' : ∫ θ in (0 : ℝ)..(2 * Real.pi), trig x θ * exp (-(((m : ℕ) : ℂ) * θ) * I) = 0 := by
      rw [intervalIntegral.integral_of_le hle]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ht] with θ h; simp [h]
    rw [h0'] at this
    have h2 : (2 * Real.pi : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    simpa [h2] using this.symm
  have : 0 < (1 / (2 * Real.pi)) := by positivity
  exact mul_pos this hpos'


lemma toeplitz_eq (w : ℝ → ℝ) (n : ℕ) : A.toeplitz w n = B.toeplitz w n := by
  ext k l
  simp only [A.toeplitz, B.toeplitz, A.coeff_eq, B.coeff]
  congr 3
  funext θ
  congr 2
  push_cast; ring

lemma geomMean_eq (w : ℝ → ℝ) : A.geomMean w = B.geomMean w := rfl

lemma det_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : M.PosDef) :
    0 < M.det.re ∧ M.det = ((M.det.re : ℝ) : ℂ) := by
  have h0 := h.det_pos
  rw [Complex.pos_iff] at h0
  refine ⟨h0.1, ?_⟩
  apply Complex.ext <;> simp [h0.2.symm]

lemma root_iff (d : ℕ → ℂ) (hd : ∀ n, 0 < (d n).re ∧ d n = (((d n).re : ℝ) : ℂ)) (G : ℝ) :
    Tendsto (fun n : ℕ => ((d n).re) ^ ((1 : ℝ) / n)) atTop (𝓝 G) ↔
    Tendsto (fun n : ℕ => d (n + 1) ^ (((n : ℂ) + 1)⁻¹)) atTop (𝓝 (G : ℂ)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have e : (fun n : ℕ => d (n + 1) ^ (((n : ℂ) + 1)⁻¹)) =
      fun n : ℕ => (((((d (n + 1)).re) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ)) : ℂ) := by
    funext n
    rw [Complex.ofReal_cpow (hd (n + 1)).1.le]
    conv_lhs => rw [(hd (n + 1)).2]
    push_cast
    simp
  rw [e]
  constructor
  · intro h; exact (Complex.continuous_ofReal.tendsto G).comp h
  · intro h
    have := (Complex.continuous_re.tendsto _).comp h
    simpa [Function.comp_def] using this

lemma hyp1 (w : ℝ → ℝ) : MeasureTheory.IntegrableOn w (Set.Icc 0 (2 * Real.pi)) ↔
    IntervalIntegrable w volume 0 (2 * Real.pi) := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]

lemma hyp2 (w : ℝ → ℝ) :
    (∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * Real.pi))), 0 < w θ) ↔
    (∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ) := by
  rw [ae_restrict_iff' measurableSet_Icc]

lemma equiv_aux (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
    (hpos : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ) :
    (Tendsto (fun n : ℕ => ((A.toeplitz w n).det.re) ^ ((1 : ℝ) / n)) atTop (𝓝 (A.geomMean w)) ↔
      Tendsto (fun n : ℕ => (B.toeplitz w (n + 1)).det ^ (((n : ℂ) + 1)⁻¹))
          atTop (𝓝 (B.geomMean w : ℂ))) := by
  simp_rw [toeplitz_eq, geomMean_eq]
  exact root_iff (fun n => (B.toeplitz w n).det) (fun n => det_real (posdef w hw hpos n)) _

/-- **Equivalence of statements A and B.** Both directions use the other statement; the only
extra input is that `det T_n(w)` is a positive real (so A's real `n`-th root of the real part
and B's principal complex power agree). -/
theorem equiv_core : A.Statement ↔ B.Statement := by
  constructor
  · intro hA w hw hpos hlog
    have hw' := (hyp1 w).2 hw
    have hpos' := (hyp2 w).2 hpos
    have hlog' := (hyp1 _).2 hlog
    obtain ⟨h1, h2⟩ := hA w hw' hpos' hlog'
    simp_rw [toeplitz_eq, geomMean_eq] at h2
    exact ⟨(equiv_aux w hw hpos).1 h1, h2⟩
  · intro hB w hw hpos hlog
    have hw' := (hyp1 w).1 hw
    have hpos' := (hyp2 w).1 hpos
    have hlog' := (hyp1 _).1 hlog
    obtain ⟨h1, h2⟩ := hB w hw' hpos' hlog'
    have h1' := (equiv_aux w hw' hpos').2 h1
    simp_rw [toeplitz_eq, geomMean_eq] at h1'
    simp_rw [toeplitz_eq, geomMean_eq]
    exact ⟨h1', h2⟩

end TuriMath.SzegoLimitTheorem.Equiv

namespace TuriMath.SzegoLimitTheorem

/-- **Equivalence of statements A and B** (see `Equiv.equiv_core`). -/
theorem equiv :
    TuriMath.SzegoLimitTheorem.A.Statement ↔ TuriMath.SzegoLimitTheorem.B.Statement :=
  TuriMath.SzegoLimitTheorem.Equiv.equiv_core

end TuriMath.SzegoLimitTheorem
