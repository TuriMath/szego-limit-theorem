# Szegő limit theorem (first Szegő theorem)

Let w be a real function on [0, 2π] with w > 0 almost everywhere, w integrable and log w integrable. Let cₖ = (1/2π) ∫₀^{2π} w(θ) e^{−ikθ} dθ be its Fourier coefficients and Tₙ(w) = (c_{k−l}) the n×n Toeplitz matrix, 0 ≤ k, l ≤ n−1. Then (det Tₙ(w))^{1/n} → G and det Tₙ(w) / det T_{n−1}(w) → G as n → ∞, where G = exp((1/2π) ∫₀^{2π} log w(θ) dθ).

This is the first Szegő theorem only, in Szegő's 1915 setting. The extra hypothesis that log w is integrable (so G is finite and positive) is stated in the issue and in `A.lean`; the degenerate case ∫ log w = −∞ is not covered.

**Source:** Wikipedia, "Szegő limit theorems" (Notation; First Szegő theorem); G. Szegő, Math. Ann. 76 (1915) 490–503.
**Status:** verified, Tier 3; proof in TuriMath/szego-limit-theorem#3.

## What is checked

`Theorems/SzegoLimitTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent (statements PR: TuriMath/szego-limit-theorem#2). To judge whether the theorem is the right one, read `A.lean`.

## Proof

Mathlib has no Toeplitz matrices, so everything is built here. By a Schur complement computed with the adjugate (`Schur.lean`), Dₙ₊₁/Dₙ is the minimum over monic polynomials p of degree n of (1/2π) ∫ w |p|², where Dₙ = det Tₙ(w). The lower bound G ≤ Dₙ₊₁/Dₙ comes from Mahler measure (Jensen's formula) and a tangent-line Jensen inequality (`Lower.lean`). For the upper bound, w is truncated below, log w is approximated in L¹ by continuous functions and then by trigonometric polynomials (Stone–Weierstrass via `span_fourier_closure_eq_top`), the analytic part is exponentiated by a truncated exp series, and dominated convergence along an a.e.-convergent subsequence finishes (`Upper.lean`, `Upper2.lean`). The ratios are therefore decreasing and converge to G, and a Cesàro argument gives the n-th root limit. No Hardy-space theory is used.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
