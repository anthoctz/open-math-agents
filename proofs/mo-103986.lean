import OMAStatements.S_mo_103986

namespace OMA.MO103986

open Polynomial OMA.S_mo_103986

/-- `1 + x + ⋯ + x^n`. -/
noncomputable abbrev P (n : ℕ) : ℕ[X] := (Finset.range (n + 1)).sum fun i => (X : ℕ[X]) ^ i

/-- One multiplication by `1 + x + ⋯ + x^n`, on coefficient functions. -/
def step (n : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum fun i => if i ≤ k then f (k - i) else 0

lemma coeff_mul_P (n : ℕ) (q : ℕ[X]) (k : ℕ) : (q * P n).coeff k = step n q.coeff k := by
  simp only [P, Finset.mul_sum, finsetSum_coeff, step, coeff_mul_X_pow']

/-- The first `B` coefficients of `(1 + x + ⋯ + x^n)^d`, as a list. -/
def coeffs (B n : ℕ) : ℕ → List ℕ
  | 0 => (List.range B).map fun k => if k = 0 then 1 else 0
  | d + 1 => (List.range B).map fun k => step n (fun j => (coeffs B n d).getD j 0) k

lemma getD_map_range (B k : ℕ) (f : ℕ → ℕ) (hk : k < B) :
    ((List.range B).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

lemma coeffs_spec (B n : ℕ) : ∀ d k, k < B → (coeffs B n d).getD k 0 = (P n ^ d).coeff k := by
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [coeffs, getD_map_range B k _ hk, pow_zero, coeff_one]
  | succ d ih =>
    intro k hk
    rw [coeffs, getD_map_range B k _ hk, pow_succ, coeff_mul_P]
    unfold step
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · exact ih (k - i) (by omega)
    · rfl

lemma M_ge : 19611175 ≤ OMA.S_mo_103986.M 4 12 := by
  have h := coeffs_spec 30 4 12 24 (by decide)
  have hv : (coeffs 30 4 12).getD 24 0 = 19611175 := by decide +kernel
  rw [hv] at h
  rw [h]
  exact Finset.le_sup (f := fun k => (P 4 ^ 12).coeff k) (by simp)

lemma C_le : OMA.S_mo_103986.C 4 12 ≤ 1663200 := by
  unfold OMA.S_mo_103986.C
  rw [Finset.sup_le_iff]
  decide +kernel

end OMA.MO103986

theorem OMA.solution : type_of% @OMA.S_mo_103986.main := by
  intro h
  have h1 := h 4 12
  have hc : (4 + 1).choose ((4 + 1) / 2) = 10 := by decide
  rw [hc] at h1
  have := OMA.MO103986.M_ge
  have := OMA.MO103986.C_le
  omega
