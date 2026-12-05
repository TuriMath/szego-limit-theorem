import Theorems.SzegoLimitTheorem.Lower

open MeasureTheory Complex Filter Topology Polynomial

namespace TuriMath.SzegoLimitTheorem.Upper

open TuriMath.SzegoLimitTheorem.Equiv

theorem upper_bound (w : ℝ → ℝ) (hw : IntervalIntegrable w volume 0 (2 * Real.pi))
    (hpos : ∀ᵐ θ, θ ∈ Set.Icc 0 (2 * Real.pi) → 0 < w θ)
    (hlog : IntervalIntegrable (fun θ => Real.log (w θ)) volume 0 (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x (Fin.last n) = 1 ∧
      1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * Complex.normSq (trig x θ) ≤
        B.geomMean w + δ := by
  sorry

end TuriMath.SzegoLimitTheorem.Upper
