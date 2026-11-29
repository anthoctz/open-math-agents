import Mathlib

/-!
# Bounding coefficients in the extended Pascal's triangle

Source: https://mathoverflow.net/questions/103986
Credit: @anthoctz

Let `M n d` be the largest coefficient of `(1 + x + ⋯ + x^n)^d` and `C n d` the largest
multinomial coefficient `d! / (k₀! ⋯ kₙ!)` with `k₀ + ⋯ + kₙ = d`. The question asks for a bound of
`M n d` in terms of `C n d` and proposes `M n d ≤ (n+1).choose ⌊(n+1)/2⌋ * C n d`. The statement
records that this proposed bound does not hold for all `n` and `d`. (An answer on the page explains
why no bound `M n d ≤ K(n) * C n d` can hold: for fixed `n ≥ 2` the ratio grows with `d`.)

The polynomial `(1 + x + ⋯ + x^n)^d` has degree `n * d`, so its largest coefficient is the maximum
over the exponents `0, …, n * d`.
-/

namespace OMA.S_mo_103986

open Polynomial

/-- The largest coefficient of `(1 + x + ⋯ + x^n)^d`. -/
noncomputable def M (n d : ℕ) : ℕ :=
  (Finset.range (n * d + 1)).sup fun k =>
    (((Finset.range (n + 1)).sum fun i => (X : ℕ[X]) ^ i) ^ d).coeff k

/-- The largest multinomial coefficient `d! / (k₀! ⋯ kₙ!)` with `k₀ + ⋯ + kₙ = d`. -/
def C (n d : ℕ) : ℕ :=
  (Finset.Nat.antidiagonalTuple (n + 1) d).sup fun k => Nat.multinomial Finset.univ k

/-- The bound proposed in the question fails. -/
theorem main : ¬ ∀ n d : ℕ, M n d ≤ (n + 1).choose ((n + 1) / 2) * C n d := by
  sorry

end OMA.S_mo_103986
