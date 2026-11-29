import OMAStatements.S_mo_253356
import Mathlib

open Matrix

namespace OMA.MO253356

/-- No real 2 × 2 data satisfy the (0,0) entries of `A² = -1`, `B² = -1` and `AB + BA = 0`. -/
lemma no_real (a b c p q r : ℝ) (E1 : a * a + b * c = -1) (E2 : p * p + q * r = -1)
    (E5 : a * p + b * r + (p * a + q * c) = 0) : False := by
  set u := (b + c) / 2
  set v := (b - c) / 2
  set s := (q + r) / 2
  set t := (q - r) / 2
  have h1 : v ^ 2 = 1 + a ^ 2 + u ^ 2 := by
    simp only [u, v]
    linear_combination (-1 : ℝ) * E1
  have h2 : t ^ 2 = 1 + p ^ 2 + s ^ 2 := by
    simp only [s, t]
    linear_combination (-1 : ℝ) * E2
  have h3 : v * t = a * p + u * s := by
    simp only [u, v, s, t]
    linear_combination (-1 / 2 : ℝ) * E5
  have key : (a * p + u * s) ^ 2 = (1 + a ^ 2 + u ^ 2) * (1 + p ^ 2 + s ^ 2) := by
    rw [← h3, mul_pow, h1, h2]
  nlinarith [sq_nonneg (a * s - u * p), sq_nonneg a, sq_nonneg u, sq_nonneg p, sq_nonneg s]

noncomputable def A0 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
noncomputable def B0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

lemma A0_sq : A0 * A0 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, mul_apply, Fin.sum_univ_two]

lemma B0_sq : B0 * B0 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B0, mul_apply, Fin.sum_univ_two]

lemma anti : A0 * B0 + B0 * A0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, B0, mul_apply, Fin.sum_univ_two]

theorem main : ∀ R : Subring ℂ, (∀ z ∈ R, z.im = 0) →
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.det = 1 ∧ B.det = 1 ∧
      A.trace ∈ R ∧ B.trace ∈ R ∧ (A * B).trace ∈ R ∧
      ¬ ∃ P : GL (Fin 2) ℂ,
        (∀ i j, ((P : Matrix (Fin 2) (Fin 2) ℂ) * A * (P⁻¹ : GL (Fin 2) ℂ)) i j ∈ R) ∧
        (∀ i j, ((P : Matrix (Fin 2) (Fin 2) ℂ) * B * (P⁻¹ : GL (Fin 2) ℂ)) i j ∈ R) := by
  intro R hR
  refine ⟨A0, B0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A0, det_fin_two]
  · simp [B0, det_fin_two]
  · have : A0.trace = 0 := by simp [A0, trace_fin_two]
    rw [this]
    exact R.zero_mem
  · have : B0.trace = 0 := by simp [B0, trace_fin_two]
    rw [this]
    exact R.zero_mem
  · have : (A0 * B0).trace = 0 := by simp [A0, B0, trace_fin_two, mul_apply, Fin.sum_univ_two]
    rw [this]
    exact R.zero_mem
  rintro ⟨P, hA, hB⟩
  have hPi : ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Units.inv_mul P
  have hPi' : (P : Matrix (Fin 2) (Fin 2) ℂ) * ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Units.mul_inv P
  set Pm : Matrix (Fin 2) (Fin 2) ℂ := (P : Matrix (Fin 2) (Fin 2) ℂ) with hPm
  set Qm : Matrix (Fin 2) (Fin 2) ℂ := ((P⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) with hQm
  have conj : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      (Pm * X * Qm) * (Pm * Y * Qm) = Pm * (X * Y) * Qm := by
    intro X Y
    calc (Pm * X * Qm) * (Pm * Y * Qm) = Pm * X * (Qm * Pm) * Y * Qm := by
          simp only [Matrix.mul_assoc]
      _ = Pm * (X * Y) * Qm := by
          rw [hPi, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  set A' := Pm * A0 * Qm with hA'
  set B' := Pm * B0 * Qm with hB'
  have hAA : A' * A' = -1 := by
    rw [hA', conj, A0_sq, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hPi']
  have hBB : B' * B' = -1 := by
    rw [hB', conj, B0_sq, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hPi']
  have hAB : A' * B' + B' * A' = 0 := by
    rw [hA', hB', conj, conj, ← Matrix.add_mul, ← Matrix.mul_add, anti, Matrix.mul_zero,
      Matrix.zero_mul]
  have hAim : ∀ i j, (A' i j).im = 0 := fun i j => hR _ (hA i j)
  have hBim : ∀ i j, (B' i j).im = 0 := fun i j => hR _ (hB i j)
  have E1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hAA
  have E2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hBB
  have E5 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hAB
  simp only [mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re, hAim, hBim,
    mul_zero, sub_zero, Matrix.neg_apply, Matrix.one_apply_eq, Complex.neg_re, Complex.one_re,
    Matrix.add_apply, Matrix.zero_apply, Complex.zero_re] at E1 E2 E5
  exact no_real _ _ _ _ _ _ E1 E2 E5

end OMA.MO253356

theorem OMA.solution : type_of% @OMA.S_mo_253356.main := OMA.MO253356.main
