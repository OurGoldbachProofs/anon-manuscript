import AlgebraicLifting.Convex.DiscPositivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Orthogonal complements of a mixed discriminant form

A single positive definite direction with negative definite orthogonal
complement suffices. Subtracting its projection also gives the strict
quadratic estimate unless the two matrices are proportional.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section

namespace AlgebraicLifting.Convex

open Matrix Finset

section Pair

variable {n : ℕ} {F : Type*} [Field F]
local notation "Mat" => Matrix (Fin (n + 2)) (Fin (n + 2)) F

/-- The two free slots come first; the remaining matrices are fixed. -/
def discPair (A : Fin n → Mat) (B C : Mat) : F :=
  mixedDisc (vecCons B (vecCons C A))

theorem discPair_symm (A : Fin n → Mat) (B C : Mat) :
    discPair A B C = discPair A C B := by
  unfold discPair
  rw [← mixedDisc_perm _ (Equiv.swap 0 1), cons_cons_comp_swap_zero_one]

theorem discPair_add (A : Fin n → Mat) (B C D : Mat) :
    discPair A (B + C) D = discPair A B D + discPair A C D :=
  (mixedDiscForm (n + 2) F).cons_add (vecCons D A) B C

theorem discPair_smul (A : Fin n → Mat) (B C : Mat) (t : F) :
    discPair A (t • B) C = t * discPair A B C :=
  (mixedDiscForm (n + 2) F).cons_smul (vecCons C A) t B

theorem discPair_quadratic (A : Fin n → Mat) (B C : Mat) (z : F) :
    discPair A (C + z • B) (C + z • B) =
      discPair A B B * z ^ 2 + 2 * discPair A B C * z + discPair A C C := by
  rw [discPair_add, discPair_smul, discPair_symm A C, discPair_symm A B,
    discPair_add, discPair_add, discPair_smul, discPair_smul, discPair_symm A C B]
  ring

end Pair

variable {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ

theorem discPair_pos (A : Fin n → Mat) {B C : Mat}
    (ha : ∀ i, (A i).PosDef) (hb : B.PosDef) (hc : C.PosDef) : 0 < discPair A B C := by
  refine mixedDisc_pos _ fun i => ?_
  refine Fin.cases hb (fun j => ?_) i
  exact Fin.cases hc (fun k => ha k) j

/-- Strict negativity on the symmetric matrices orthogonal to B. -/
def discNegative (A : Fin n → Mat) (B : Mat) : Prop :=
  ∀ C : Mat, C.IsSymm → discPair A B C = 0 → C ≠ 0 → discPair A C C < 0

theorem discPair_shift (A : Fin n → Mat) (B C D : Mat) (t : ℝ) :
    discPair A D (C + t • B) = discPair A D C + t * discPair A D B := by
  rw [discPair_symm, discPair_add, discPair_smul,
    discPair_symm A C D, discPair_symm A B D]

theorem symm_shift {B C : Mat} (hb : B.PosDef) (hc : C.IsSymm) (t : ℝ) :
    (C + t • B).IsSymm := by
  unfold IsSymm
  rw [transpose_add, transpose_smul, hb.isHermitian.isSymm.eq, hc.eq]

theorem discNegative.change_direction {A : Fin n → Mat} {D B : Mat}
    (h : discNegative A D) (ha : ∀ i, (A i).PosDef) (hd : D.PosDef) (hb : B.PosDef) :
    discNegative A B := by
  intro C hc he hn
  let t := -(discPair A D C) / discPair A D B
  have hp := discPair_pos A ha hd hb
  have hz : discPair A D (C + t • B) = 0 := by
    rw [discPair_shift, div_mul_cancel₀ _ hp.ne', add_neg_cancel]
  have hne : C + t • B ≠ 0 := by
    intro h0
    have hh := discPair_shift A B C B t
    have hz' : discPair A B (0 : Mat) = 0 := by
      simpa using discPair_shift A B (0 : Mat) B 1
    rw [h0, hz', he, zero_add] at hh
    have ht := (mul_eq_zero.mp hh.symm).resolve_right (discPair_pos A ha hb hb).ne'
    exact hn (by simpa [ht] using h0)
  have hq := h _ (symm_shift hb hc t) hz hne
  rw [discPair_quadratic, he, mul_zero, zero_mul, add_zero] at hq
  exact lt_of_le_of_lt (le_add_of_nonneg_left
    (mul_nonneg (discPair_pos A ha hb hb).le (sq_nonneg t))) hq

theorem discNegative.bound {A : Fin n → Mat} {B C : Mat}
    (h : discNegative A B) (ha : ∀ i, (A i).PosDef) (hb : B.PosDef) (hc : C.IsSymm) :
    discPair A C C ≤ discPair A B C ^ 2 / discPair A B B ∧
    ((¬ ∃ t : ℝ, C = t • B) → discPair A C C < discPair A B C ^ 2 / discPair A B B) := by
  let t := -(discPair A B C) / discPair A B B
  have hp := discPair_pos A ha hb hb
  have hz : discPair A B (C + t • B) = 0 := by
    rw [discPair_shift, div_mul_cancel₀ _ hp.ne', add_neg_cancel]
  have he : discPair A (C + t • B) (C + t • B) =
      discPair A C C - discPair A B C ^ 2 / discPair A B B := by
    rw [discPair_quadratic]
    dsimp [t]
    field_simp
    ring
  by_cases hn : C + t • B = 0
  · have hz' : discPair A (0 : Mat) (0 : Mat) = 0 := by
      simpa using discPair_smul A B (0 : Mat) 0
    rw [hn, hz'] at he
    refine ⟨(sub_eq_zero.mp he.symm).le, fun h' => (h' ⟨-t, ?_⟩).elim⟩
    rw [neg_smul]
    exact (neg_eq_of_add_eq_zero_left hn).symm
  have ht := h _ (symm_shift hb hc t) hz hn
  rw [he, sub_neg] at ht
  exact ⟨ht.le, fun _ => ht⟩

/-- Two-dimensional base of the principal-minor induction. -/
theorem discNegative_two (A : Fin 0 → Matrix (Fin 2) (Fin 2) ℝ) :
    discNegative A 1 := by
  intro C hc he hn
  have h0 := mixedDisc_one (vecCons C A)
  change (↑(0 : ℕ) + 2 : ℝ) * discPair A 1 C = _ at h0
  rw [he, mul_zero, Fin.sum_univ_two] at h0
  have h1 (i : Fin 2) :
      mixedDisc (fun k => omitIndex i (vecCons C A k)) = C (i.succAbove 0) (i.succAbove 0) := by
    have e : (fun k => omitIndex i (vecCons C A k)) = fun _ => omitIndex i C := by
      funext k
      rw [show k = 0 from Subsingleton.elim _ _, cons_val_zero]
    rw [e, mixedDisc_const, det_fin_one]
    rfl
  rw [h1, h1] at h0
  have hd : 0 = C 1 1 + C 0 0 := h0
  have hconst : vecCons C (vecCons C A) = fun _ => C := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [discPair, hconst, mixedDisc_const, det_fin_two, hc.apply 0 1]
  have he' := (neg_eq_of_add_eq_zero_left hd.symm).symm
  rw [he']
  have hsq : 0 < (C 0 0)^2 + (C 0 1)^2 := by
    by_contra! h
    have hu : C 0 0 = 0 := by nlinarith only [h, sq_nonneg (C 0 1)]
    have hv : C 0 1 = 0 := by nlinarith only [h, sq_nonneg (C 0 0)]
    apply hn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc.apply 0 1, he', hu, hv]
  linarith only [hsq]

end AlgebraicLifting.Convex
