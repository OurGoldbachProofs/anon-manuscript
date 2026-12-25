import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Minor

open Matrix Finset

variable {A : Type*} [CommRing A] {ι σ : Type*} {k : ℕ}

/-- A determinant with variable initial column. The size is `k + 1`. -/
def v (X : Matrix ι σ A) (P : Fin (k + 1) → ι) (J : Fin k → σ) (a : σ) : A :=
  (X.submatrix P (Fin.cons a J : Fin (k + 1) → σ)).det

def cof (X : Matrix ι σ A) (P : Fin (k + 1) → ι) (J : Fin k → σ) (i : Fin (k + 1)) : A :=
  (-1 : A) ^ i.val * (X.submatrix (P ∘ i.succAbove) J).det

theorem expand (X : Matrix ι σ A) (P : Fin (k + 1) → ι) (J : Fin k → σ) (a : σ) :
    v X P J a = ∑ i, cof X P J i * X (P i) a := by
  rw [v, det_succ_column_zero]
  refine sum_congr rfl fun i _ => ?_
  have he : (X.submatrix P (Fin.cons a J : Fin (k + 1) → σ)).submatrix i.succAbove
      Fin.succ = X.submatrix (P ∘ i.succAbove) J := by
    ext
    simp
  rw [he, submatrix_apply, Fin.cons_zero, cof]
  ring

theorem vanish (X : Matrix ι σ A) (P : Fin (k + 1) → ι) (J : Fin k → σ) (i : Fin k) :
    v X P J (J i) = 0 := by
  apply det_zero_of_column_eq (Fin.succ_ne_zero i)
  intro r
  simp

/-- Border an existing rectangular minor by one row. -/
def border (X : Matrix ι σ A) (P : Fin (k + 1) → ι) (C : Fin (k + 2) → σ)
    (x : σ → A) : Matrix (Fin (k + 2)) (Fin (k + 2)) A :=
  Matrix.of fun i j => (Fin.cons x (fun t => X (P t)) : Fin (k + 2) → σ → A) i (C j)

theorem border_sum (X : Matrix ι σ A) (P Q : Fin (k + 1) → ι) (C : Fin (k + 2) → σ)
    (J : Fin k → σ) :
    (border X P C (v X Q J)).det =
    ∑ i, cof X Q J i * (X.submatrix (Fin.cons (Q i) P : Fin (k + 2) → ι) C).det := by
  simp only [det_succ_row_zero (n := k + 1), border, of_apply, Fin.cons_zero, submatrix_apply,
    expand X Q J, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : (Matrix.of fun (r c : Fin (k + 2)) =>
      (Fin.cons (v X Q J) (fun t => X (P t)) : Fin (k + 2) → σ → A) r (C c)).submatrix
      Fin.succ j.succAbove =
      (X.submatrix (Fin.cons (Q i) P : Fin (k + 2) → ι) C).submatrix Fin.succ j.succAbove := by
    ext
    simp
  rw [he]
  ring

theorem border_eval (X : Matrix ι σ A) (P Q : Fin (k + 1) → ι) (J : Fin k → σ)
    (u a : σ) :
    (border X P (Fin.cons a (Fin.cons u J : Fin (k + 1) → σ) : Fin (k + 2) → σ)
      (v X Q J)).det =
    v X P J u * v X Q J a - v X Q J u * v X P J a := by
  let C : Fin (k + 2) → σ := Fin.cons a (Fin.cons u J : Fin (k + 1) → σ)
  let D := border X P C (v X Q J)
  have h₁ : D.submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
      X.submatrix P (Fin.cons u J : Fin (k + 1) → σ) := by
    ext
    simp [D, C, border]
  have h₂ : D.submatrix Fin.succ (0 : Fin (k + 1)).succ.succAbove =
      X.submatrix P (Fin.cons a J : Fin (k + 1) → σ) := by
    ext i j
    cases j using Fin.cases with
    | zero => simp [D, C, border]
    | succ j => simp [D, C, border]
  change D.det = _
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, h₁, h₂]
  simp [D, C, border, vanish]
  unfold v
  ring

theorem exchange_zero (X : Matrix ι σ A) (u : σ)
    (h : ∀ (R : Fin (k + 2) → ι) (C : Fin (k + 1) → σ), v X R C u = 0)
    (P Q : Fin (k + 1) → ι) (J : Fin k → σ) (a : σ) :
    v X P J u * v X Q J a = v X Q J u * v X P J a := by
  apply sub_eq_zero.mp
  rw [← border_eval, border_sum]
  apply sum_eq_zero
  intro i _
  let C : Fin (k + 2) → σ := Fin.cons a (Fin.cons u J : Fin (k + 1) → σ)
  let R : Fin (k + 2) → ι := Fin.cons (Q i) P
  let e := Equiv.swap (0 : Fin (k + 2)) (Fin.succ (0 : Fin (k + 1)))
  have he : (X.submatrix R (Fin.cons u (Fin.cons a J : Fin (k + 1) → σ)
      : Fin (k + 2) → σ)).submatrix id e = X.submatrix R C := by
    ext r j
    cases j using Fin.cases with
    | zero => simp [C, e]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [C, e]
      | succ j =>
        have h₁ : j.succ.succ ≠ 1 := by
          rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]
          exact Fin.succ_ne_zero _
        simp [C, e, Equiv.swap_apply_def, h₁]
  change cof X Q J i * (X.submatrix R C).det = _
  rw [← he, det_permute', ← v, h, mul_zero, mul_zero]

/-- Two arbitrary slots may be swapped under one additional minor. -/
theorem swap_of_exchange {τ : Type*} (w : τ → σ → A) (u : σ)
    (h : ∀ P Q a, w P u * w Q a = w Q u * w P a) (P Q L : τ) (a b : σ) :
    w P u * (w Q a * w L b) = w P u * (w Q b * w L a) := by
  calc
    _ = w Q u * w P a * w L b := by rw [← mul_assoc, h]
    _ = w L u * w P a * w Q b := by rw [mul_right_comm, h Q L, mul_right_comm]
    _ = _ := by rw [h L P, mul_assoc, mul_comm (w L a)]

/-- All size `k + 1` minors containing the distinguished column `u`.
Repeated indices are allowed. -/
def minors (X : Matrix ι σ A) (u : σ) (k : ℕ) : Ideal A :=
  Ideal.span {x | ∃ (P : Fin (k + 1) → ι) (J : Fin k → σ), v X P J u = x}

theorem mem_minors (X : Matrix ι σ A) (u : σ) (P : Fin (k + 1) → ι) (J : Fin k → σ) :
    v X P J u ∈ minors X u k :=
  Ideal.subset_span ⟨P, J, rfl⟩

theorem map_v {D : Type*} [CommRing D] (f : A →+* D) (X : Matrix ι σ A)
    (P : Fin (k + 1) → ι) (J : Fin k → σ) (a : σ) :
    f (v X P J a) = v (X.map f) P J a := by
  rw [v, v, RingHom.map_det]
  rfl

theorem exchange_mod (X : Matrix ι σ A) (u : σ)
    (P Q : Fin (k + 1) → ι) (J : Fin k → σ) (a : σ) :
    v X P J u * v X Q J a - v X Q J u * v X P J a ∈ minors X u (k + 1) := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_mul, map_mul, map_v, map_v, map_v, map_v, sub_eq_zero]
  apply exchange_zero
  intro R C
  rw [← map_v]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_minors X u R C)

theorem swap_mod (X : Matrix ι σ A) (u : σ)
    (P Q L : Fin (k + 1) → ι) (J : Fin k → σ) (a b : σ) :
    v X P J u * (v X Q J a * v X L J b - v X Q J b * v X L J a) ∈ minors X u (k + 1) := by
  let f := Ideal.Quotient.mk (minors X u (k + 1))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul, map_sub, map_mul, map_mul, mul_sub, sub_eq_zero]
  apply swap_of_exchange (fun T c => f (v X T J c)) u _ P Q L a b
  intro S T c
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (exchange_mod X u S T J c)

end TensorRigidity.Minor
