import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GraphMatroid
open Equiv Finset

structure Latin (I : Type*) where
  row : I → Perm I
  col : I → Perm I
  cell : ∀ i j, row i j = col j i

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem latinExt {x y : Latin I} (h : x.row = y.row) : x = y := by
  have e : x.col = y.col := by
    funext j
    ext i
    rw [← x.cell, ← y.cell, h]
  cases x
  cases y
  congr

instance : Finite (Latin I) := Finite.of_injective Latin.row fun _ _ => latinExt

def latinSign (x : Latin I) : ℤ :=
  (∏ i, ((Perm.sign (x.row i) : ℤˣ) : ℤ)) * ∏ j, ((Perm.sign (x.col j) : ℤˣ) : ℤ)

def relabel (a : Perm I) (x : Latin I) : Latin I where
  row i := a * x.row i
  col j := a * x.col j
  cell i j := congrArg a (x.cell i j)

theorem labelSign (a : Perm I) (x : Latin I) : latinSign (relabel a x) = latinSign x := by
  simp only [latinSign, relabel, map_mul, Units.val_mul, prod_mul_distrib]
  have he : (∏ _i : I, ((Perm.sign a : ℤˣ) : ℤ)) *
      (∏ _i : I, ((Perm.sign a : ℤˣ) : ℤ)) = 1 := by
    rw [← prod_mul_distrib]
    rcases Int.units_eq_one_or (Perm.sign a) with h | h <;> simp [h]
  rw [mul_mul_mul_comm, he, one_mul]

def normalization (i : I) : Latin I ≃ Perm I × {x : Latin I // x.row i = 1} where
  toFun x := (x.row i, ⟨relabel (x.row i)⁻¹ x, inv_mul_cancel _⟩)
  invFun t := relabel t.1 t.2.val
  left_inv x := latinExt (by funext j; exact mul_inv_cancel_left _ _)
  right_inv t := by
    apply Prod.ext
    · change t.1 * t.2.val.row i = _
      rw [t.2.property, mul_one]
    · apply Subtype.ext
      apply latinExt
      funext j
      change (t.1 * t.2.val.row i)⁻¹ * (t.1 * t.2.val.row j) = _
      rw [t.2.property, mul_one, inv_mul_cancel_left]

open scoped Classical in
theorem latinFactor (i : I) [Fintype (Latin I)] :
    (↑(Fintype.card I).factorial : ℤ) ∣ ∑ x : Latin I, latinSign x := by
  classical
  let N := {x : Latin I // x.row i = 1}
  let _ := Fintype.ofFinite N
  refine ⟨∑ x : N, latinSign x.val, ?_⟩
  rw [← Equiv.sum_comp (normalization i).symm latinSign, Fintype.sum_prod_type]
  change (∑ a : Perm I, ∑ x : N, latinSign (relabel a x.val)) = _
  simp only [labelSign, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

def permuteRows (a : Perm I) (x : Latin I) : Latin I where
  row i := x.row (a i)
  col j := x.col j * a
  cell i j := x.cell (a i) j

theorem rowSign (a : Perm I) (x : Latin I) : latinSign (permuteRows a x) =
    latinSign x * ((Perm.sign a : ℤˣ) : ℤ) ^ Fintype.card I := by
  simp only [latinSign, permuteRows, map_mul, Units.val_mul, prod_mul_distrib]
  rw [Equiv.prod_comp a (fun i => ((Perm.sign (x.row i) : ℤˣ) : ℤ)),
    prod_const, card_univ, mul_assoc]

theorem oddLatin [Fintype (Latin I)] {i j : I} (hne : i ≠ j)
    (h : Odd (Fintype.card I)) : ∑ x : Latin I, latinSign x = 0 := by
  let a := Equiv.swap i j
  let e : Latin I ≃ Latin I := {
    toFun := permuteRows a
    invFun := permuteRows a
    left_inv := fun x => latinExt (by funext k; simp [permuteRows, a])
    right_inv := fun x => latinExt (by funext k; simp [permuteRows, a]) }
  have he := Equiv.sum_comp e latinSign
  change (∑ x, latinSign (permuteRows a x)) = _ at he
  simp only [rowSign, a, Perm.sign_swap hne, Units.val_neg, Units.val_one,
    h.neg_one_pow, mul_neg_one, sum_neg_distrib] at he
  omega

end GraphMatroid
