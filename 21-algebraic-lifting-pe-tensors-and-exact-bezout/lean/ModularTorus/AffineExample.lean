import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ModularTorus.AffineExample
open Finset Matrix

variable {I R : Type} [Fintype I] [CommRing R] {d : ℕ}

/-- Two internal labels and the external labels I. The first slot is
separated from the d remaining slots for evaluation of the flattening. -/
def form (A : Finset I) (t : I → R) (x y : R)
    (f : I ⊕ Bool → R) (g : Fin d → I ⊕ Bool → R) : R :=
  let a := Sum.inr (α := I) false
  let b := Sum.inr (α := I) true
  let X := f a * ∏ j, g j a
  let Y := f b * ∏ j, g j b
  let Z := (f a + f b) * ∏ j, (g j a + g j b)
  (∑ i, t i * f (.inl i) * ∏ j, g j (.inl i)) + x*X + y*Y +
    (1 - ∑ i ∈ A, t i) * (Z - X - Y)

/-- This is a ring identity and applies in particular to indeterminates
in a polynomial ring. -/
theorem formal_diagonal (A : Finset I) (t : I → R) (x y : R)
    (f : I ⊕ Bool → R) (p e : ℕ) [ExpChar R p] (hd : d+1 = p^e) :
    form A t x y f (fun _ : Fin d => f) =
      (∑ i, t i * f (.inl i)^(d+1)) + x * f (.inr false)^(d+1) +
        y * f (.inr true)^(d+1) := by
  have hx (v : R) : v * v^d = v^(p^e) := by rw [← hd, pow_succ']
  simp only [form, prod_const, card_univ, Fintype.card_fin, mul_assoc, hx, hd,
    add_pow_expChar_pow, add_sub_cancel_left, sub_self, mul_zero, add_zero]

variable [DecidableEq I]

def basis (R : Type) [CommRing R] (i j : I ⊕ Bool) : R := if i = j then 1 else 0

def flatten (d : ℕ) (A : Finset I) (t : I → R) (x y : R) :
    Matrix (I ⊕ Bool) (Fin d → I ⊕ Bool) R :=
  of fun i w => form A t x y (basis R i) (fun j => basis R (w j))

theorem background (A : Finset I) (hd : 0 < d) :
    flatten d A (fun _ => (0:R)) 0 0 (.inr false) (fun _ => .inr true) = 1 := by
  simp [flatten, form, basis, zero_pow hd.ne']

variable {K : Type} [Field K] [DecidableEq K]

theorem hit_rank (A : Finset I) (t : I → K) (ht : ∑ i ∈ A, t i = 1) (hd : 0 < d) :
    (flatten d A t 0 0).rank = #{i | t i ≠ 0} := by
  let J : Matrix (I ⊕ Bool) I K := of fun i j => basis K i (.inl j)
  let B : Matrix I (Fin d → I ⊕ Bool) K :=
    of fun i w => ∏ j, basis K (w j) (.inl i)
  have eq : flatten d A t 0 0 = J * (diagonal t * B) := by
    ext i w
    rw [Matrix.mul_apply]
    simp only [flatten, of_apply, form, ht, sub_self, zero_mul, add_zero,
      diagonal_mul, J, B]
    apply sum_congr rfl
    intro j _
    ring
  have sub : (flatten d A t 0 0).submatrix Sum.inl (fun j _ => Sum.inl j) =
      diagonal t := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [flatten, form, ht, basis, ite_mul, mul_ite]
    · simp [flatten, form, ht, basis, ite_mul, mul_ite, h, Ne.symm h, zero_pow hd.ne']
  have hr : (diagonal t).rank = #{i | t i ≠ 0} := by
    rw [rank_diagonal, Fintype.card_subtype]
  rw [← hr]
  apply le_antisymm
  · rw [eq]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  · conv_lhs => rw [← sub]
    exact rank_submatrix_le _ _ _

end ModularTorus.AffineExample
