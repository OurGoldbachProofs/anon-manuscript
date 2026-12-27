module
public import InterlacingAndEntropy.EntropyEquality

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace InterlacingAndEntropy.Entropy
open Finset Real
open scoped Classical

/-- The singleton entry two, with integral row sum two. -/
theorem singleton_two :
    let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 2
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = (2:ℕ)) ∧
    (∏ _i : Unit, ((2:ℕ).factorial : ℝ) ^ (1 / (2:ℝ))) < A.permanent := by
  dsimp
  refine ⟨fun _ _ => by norm_num, fun _ => by simp, ?_⟩
  rw [Matrix.permanent_unique, Matrix.of_apply, Fintype.prod_unique, ← Real.sqrt_eq_rpow,
    Real.sqrt_lt (by positivity) (by norm_num)]
  norm_num [Nat.factorial]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def twoBlocks (I J : Type) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  Matrix.of fun i j => if i.isLeft = j.isLeft then 1 else 0

theorem two_blocks_equality :
    (twoBlocks I J).permanent = bound (rows (twoBlocks I J)) := by
  have hb : ∀ i j, twoBlocks I J i j = 0 ∨ twoBlocks I J i j = 1 := by
    intro i j
    rw [twoBlocks, Matrix.of_apply]
    split <;> simp
  apply (bregman_iff _ hb).mpr
  refine ⟨Equiv.refl _, fun i j => ?_⟩
  constructor
  · intro h
    have h' : i.isLeft = j.isLeft := by simpa [twoBlocks] using h
    ext k
    simp [rows, twoBlocks, h']
  · intro h
    have hj : j ∈ rows (twoBlocks I J) j := by simp [rows, twoBlocks]
    rw [← h] at hj
    exact (mem_filter.mp hj).2

theorem two_blocks_count [Nonempty I] [Nonempty J] :
    (twoBlocks I J).permanent =
    (Nat.factorial (Fintype.card I) : ℝ) * Nat.factorial (Fintype.card J) := by
  have hr (i : I ⊕ J) : #(rows (twoBlocks I J) i) =
      if i.isLeft then Fintype.card I else Fintype.card J := by
    rw [rows, card_eq_sum_ones, sum_filter]
    rw [Fintype.sum_sum_type]
    cases i <;> simp [twoBlocks]
  rw [two_blocks_equality, bound, Fintype.prod_sum_type]
  simp only [hr, Sum.isLeft_inl, Sum.isLeft_inr, Bool.false_eq_true, ite_true, ite_false,
    prod_const, card_univ, one_div, Real.rpow_inv_natCast_pow
      (Nat.cast_nonneg _) (Fintype.card_pos.ne')]

theorem two_three :
    (twoBlocks (Fin 2) (Fin 3)).permanent = 12 := by
  rw [two_blocks_count]
  norm_num [Nat.factorial]

end InterlacingAndEntropy.Entropy
