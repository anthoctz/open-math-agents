import OMAStatements.S_mo_116019
import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.MO116019

/-- Coordinate form of the operator norm bound. -/
lemma sum_sq_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (x : n → ℝ) : ∑ i, (M *ᵥ x) i ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, x j ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  simpa using h2

/-- A coordinate bound gives an operator norm bound. -/
lemma norm_sq_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (d : ℝ) (hd : 0 ≤ d) (h : ∀ x : n → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ d * ∑ j, x j ^ 2) :
    ‖M‖ ^ 2 ≤ d := by
  have hc : ‖M‖ ≤ Real.sqrt d := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg d) fun x => ?_
    have hx := h (WithLp.ofLp x)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hd,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa [Matrix.toEuclideanLin_apply] using hx
  calc ‖M‖ ^ 2 ≤ Real.sqrt d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ = d := Real.sq_sqrt hd

lemma norm_le_one_of {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (h : ∀ x : n → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ j, x j ^ 2) : ‖M‖ ≤ 1 := by
  have := norm_sq_le M 1 zero_le_one (fun x => by simpa using h x)
  nlinarith [norm_nonneg M]

lemma norm_fromBlocks_le {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (X : Matrix a a ℝ) (c : ℝ) (hX : ‖X‖ ≤ c) (h1 : 1 ≤ c) :
    ‖fromBlocks X 0 0 (1 : Matrix b b ℝ)‖ ≤ c := by
  have h := norm_sq_le (fromBlocks X 0 0 (1 : Matrix b b ℝ)) (c ^ 2) (by positivity) (fun x => by
    rw [fromBlocks_mulVec]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero,
      zero_add, one_mulVec]
    have h1' := sum_sq_le X (fun i => x (Sum.inl i))
    have hX2 : ‖X‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
    have hs1 : 0 ≤ ∑ i, x (Sum.inl i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hs2 : 0 ≤ ∑ i, x (Sum.inr i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hc2 : 1 ≤ c ^ 2 := by nlinarith
    simp only [Function.comp_def] at *
    nlinarith)
  nlinarith [norm_nonneg (fromBlocks X 0 0 (1 : Matrix b b ℝ))]

lemma norm_transpose' {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

theorem general (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ) (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m) (hS : OMA.S_mo_116019.Setup A₀ A₁ Q R) :
    IsUnit (fromCols Q A₁).det ∧
      OMA.S_mo_116019.cond (fromCols Q A₁) ≤ OMA.S_mo_116019.cond (fromCols A₀ A₁) ^ 2 := by
  obtain ⟨hcol, hQ, -, hA0, hdet⟩ := hS
  set A := fromCols A₀ A₁ with hAdef
  let E : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ := fromRows 1 0
  let P : Matrix (Fin m) (Fin m ⊕ Fin k) ℝ := fromCols 1 0
  have hAE : A * E = A₀ := by simp [A, E, fromCols_mul_fromRows]
  have hPE : P * E = 1 := by simp [P, E, fromCols_mul_fromRows]
  have hAinv : A⁻¹ * A = 1 := nonsing_inv_mul A hdet
  have hAinv' : A * A⁻¹ = 1 := mul_nonsing_inv A hdet
  have hEinv : A⁻¹ * A₀ = E := by rw [← hAE, ← Matrix.mul_assoc, hAinv, Matrix.one_mul]
  set Ri := P * A⁻¹ * Q with hRi
  have hRiR : Ri * R = 1 := by
    rw [hRi, Matrix.mul_assoc, Matrix.mul_assoc, ← hA0, hEinv, hPE]
  have hRRi : R * Ri = 1 := mul_eq_one_comm.mp hRiR
  have hQR : A₀ * Ri = Q := by rw [hA0, Matrix.mul_assoc, hRRi, Matrix.mul_one]
  let S : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := fromBlocks Ri 0 0 1
  let T : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := fromBlocks R 0 0 1
  have hAS : A * S = fromCols Q A₁ := by
    simp [A, S, fromCols_mul_fromBlocks, hQR]
  have hST : S * T = 1 := by
    simp [S, T, fromBlocks_multiply, hRiR, fromBlocks_one]
  have hright : fromCols Q A₁ * (T * A⁻¹) = 1 := by
    rw [← hAS, Matrix.mul_assoc, ← Matrix.mul_assoc S, hST, Matrix.one_mul, hAinv']
  have hinv : (fromCols Q A₁)⁻¹ = T * A⁻¹ := inv_eq_right_inv hright
  refine ⟨isUnit_det_of_right_inverse hright, ?_⟩
  -- norm estimates
  have nE : ‖E‖ ≤ 1 := norm_le_one_of E (fun x => by
    simp [E, fromRows_mulVec, Fintype.sum_sum_type])
  have nP : ‖P‖ ≤ 1 := norm_le_one_of P (fun x => by
    simp only [P, fromCols_mulVec, one_mulVec, zero_mulVec, add_zero, Fintype.sum_sum_type]
    have : 0 ≤ ∑ i, x (Sum.inr i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [Function.comp_def]
    linarith)
  have nQ : ‖Q‖ ≤ 1 := by
    have h1 : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ 1 := norm_le_one_of _ (fun x => by simp)
    have h2 : ‖Q‖ * ‖Q‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hQ]
      exact h1
    nlinarith [norm_nonneg Q]
  have nA0 : 0 ≤ ‖A⁻¹‖ := norm_nonneg _
  have nRi : ‖Ri‖ ≤ ‖A⁻¹‖ := by
    calc ‖Ri‖ ≤ ‖P * A⁻¹‖ * ‖Q‖ := l2_opNorm_mul _ _
      _ ≤ (‖P‖ * ‖A⁻¹‖) * 1 := by
          gcongr
          exact l2_opNorm_mul _ _
      _ ≤ (1 * ‖A⁻¹‖) * 1 := by gcongr
      _ = ‖A⁻¹‖ := by ring
  have hRform : R = Qᵀ * A * E := by
    rw [Matrix.mul_assoc, hAE, hA0, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have nR : ‖R‖ ≤ ‖A‖ := by
    rw [hRform]
    calc ‖Qᵀ * A * E‖ ≤ ‖Qᵀ * A‖ * ‖E‖ := l2_opNorm_mul _ _
      _ ≤ (‖Qᵀ‖ * ‖A‖) * 1 := by
          gcongr
          exact l2_opNorm_mul _ _
      _ ≤ (1 * ‖A‖) * 1 := by
          gcongr
          rw [norm_transpose']
          exact nQ
      _ = ‖A‖ := by ring
  -- the norms of A and A⁻¹ are at least 1
  set j0 : Fin m := ⟨0, hm⟩
  set x : Fin m ⊕ Fin k → ℝ := Pi.single (Sum.inl j0) 1 with hx
  have hxs : ∑ i, x i ^ 2 = 1 := by
    rw [Finset.sum_eq_single (Sum.inl j0)]
    · simp [x]
    · intro b _ hb
      simp [x, Pi.single_apply, hb]
    · simp
  have hAx : ∑ i, (A *ᵥ x) i ^ 2 = 1 := by
    have : A *ᵥ x = fun i => A₀ i j0 := by
      ext i
      simp [x, A, mulVec_single_one]
    rw [this]
    exact hcol j0
  have one_le_A : 1 ≤ ‖A‖ := by
    have := sum_sq_le A x
    rw [hAx, hxs] at this
    nlinarith [norm_nonneg A]
  have one_le_Ai : 1 ≤ ‖A⁻¹‖ := by
    have := sum_sq_le A⁻¹ (A *ᵥ x)
    rw [mulVec_mulVec, hAinv, one_mulVec, hAx, hxs] at this
    nlinarith
  have nS : ‖S‖ ≤ ‖A⁻¹‖ := norm_fromBlocks_le Ri _ nRi one_le_Ai
  have nT : ‖T‖ ≤ ‖A‖ := norm_fromBlocks_le R _ nR one_le_A
  unfold OMA.S_mo_116019.cond
  rw [hinv, ← hAS]
  have h1 : ‖A * S‖ ≤ ‖A‖ * ‖A⁻¹‖ :=
    (l2_opNorm_mul _ _).trans (by gcongr)
  have h2 : ‖T * A⁻¹‖ ≤ ‖A‖ * ‖A⁻¹‖ :=
    (l2_opNorm_mul _ _).trans (by gcongr)
  calc ‖A * S‖ * ‖T * A⁻¹‖ ≤ (‖A‖ * ‖A⁻¹‖) * (‖A‖ * ‖A⁻¹‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (‖A‖ * ‖A⁻¹‖) ^ 2 := by ring

/-! The explicit example, with m = 2 and k = 1. -/

noncomputable def R2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 5; 0, 4 / 5]
noncomputable def A0e : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := fromRows R2 0
noncomputable def A1e : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ := fromRows !![2; 1] !![1]
noncomputable def Qe : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := fromRows 1 0
noncomputable def Binv : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks !![1, -3 / 4; 0, 5 / 4] !![-5 / 4; -5 / 4] 0 !![1]
noncomputable def Cinv : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  fromBlocks 1 !![-2; -1] 0 !![1]

lemma A_Binv : fromCols A0e A1e * Binv = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [A0e, A1e, Binv, R2, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      one_apply] <;> norm_num

lemma A2_Cinv : fromCols Qe A1e * Cinv = 1 := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Qe, A1e, Cinv, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      one_apply] <;> norm_num

theorem example_part : ∃ (A₀ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ)
    (A₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ)
    (Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
    OMA.S_mo_116019.Setup A₀ A₁ Q R ∧
      OMA.S_mo_116019.cond (fromCols A₀ A₁) < OMA.S_mo_116019.cond (fromCols Q A₁) := by
  refine ⟨A0e, A1e, Qe, R2, ⟨?_, ?_, ?_, ?_, isUnit_det_of_right_inverse A_Binv⟩, ?_⟩
  · intro j
    fin_cases j <;> simp [A0e, R2, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  · simp [Qe, transpose_fromRows, fromCols_mul_fromRows]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R2]
  · simp [A0e, Qe, fromRows_mul]
  · unfold OMA.S_mo_116019.cond
    rw [inv_eq_right_inv A_Binv, inv_eq_right_inv A2_Cinv]
    -- upper bounds for the original matrix
    have hA : ‖fromCols A0e A1e‖ ^ 2 ≤ 15 / 2 := norm_sq_le _ _ (by norm_num) (fun x => by
      simp [A0e, A1e, R2, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x (Sum.inl 0) - 6 / 65 * x (Sum.inl 1) - 4 / 13 * x (Sum.inr 0)),
        sq_nonneg (x (Sum.inl 1) - 20 / 59 * x (Sum.inr 0)), sq_nonneg (x (Sum.inr 0))])
    have hB : ‖Binv‖ ^ 2 ≤ 47 / 10 := norm_sq_le _ _ (by norm_num) (fun x => by
      simp [Binv, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x (Sum.inl 0) + 15 / 74 * x (Sum.inl 1) + 25 / 74 * x (Sum.inr 0)),
        sq_nonneg (x (Sum.inl 1) + 25 / 163 * x (Sum.inr 0)), sq_nonneg (x (Sum.inr 0))])
    -- lower bounds for the new matrix
    have hA' := sum_sq_le (fromCols Qe A1e) (Sum.elim ![2, 1] ![6])
    have hC := sum_sq_le Cinv (Sum.elim ![-2, -1] ![6])
    have n3 := norm_nonneg (fromCols Qe A1e)
    have n4 := norm_nonneg Cinv
    generalize ‖fromCols Qe A1e‖ = N3 at hA' n3 ⊢
    generalize ‖Cinv‖ = N4 at hC n4 ⊢
    simp [Qe, A1e, Cinv, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] at hA' hC
    norm_num at hA' hC
    have n1 := norm_nonneg (fromCols A0e A1e)
    have n2 := norm_nonneg Binv
    have hlow : (281 / 41 : ℝ) ^ 2 ≤ (N3 * N4) ^ 2 := by
      rw [mul_pow]
      have e1 : 281 / 41 ≤ N3 ^ 2 := by linarith
      have e2 : 281 / 41 ≤ N4 ^ 2 := by linarith
      calc (281 / 41 : ℝ) ^ 2 = (281 / 41) * (281 / 41) := by ring
        _ ≤ N3 ^ 2 * N4 ^ 2 := mul_le_mul e1 e2 (by norm_num) (by positivity)
    have hup : (‖fromCols A0e A1e‖ * ‖Binv‖) ^ 2 ≤ 15 / 2 * (47 / 10) := by
      rw [mul_pow]
      exact mul_le_mul hA hB (by positivity) (by norm_num)
    have hlt : (‖fromCols A0e A1e‖ * ‖Binv‖) ^ 2 < (N3 * N4) ^ 2 := by
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt

theorem main :
    (∃ (A₀ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (A₁ : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ)
        (Q : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
        OMA.S_mo_116019.Setup A₀ A₁ Q R ∧
          OMA.S_mo_116019.cond (fromCols A₀ A₁) < OMA.S_mo_116019.cond (fromCols Q A₁)) ∧
    (∀ (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ)
        (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
        0 < m → OMA.S_mo_116019.Setup A₀ A₁ Q R →
        IsUnit (fromCols Q A₁).det ∧
          OMA.S_mo_116019.cond (fromCols Q A₁) ≤ OMA.S_mo_116019.cond (fromCols A₀ A₁) ^ 2) :=
  ⟨example_part, fun m k A₀ A₁ Q R hm hS => general m k A₀ A₁ Q R hm hS⟩

end OMA.MO116019

theorem OMA.solution : type_of% @OMA.S_mo_116019.main := OMA.MO116019.main
