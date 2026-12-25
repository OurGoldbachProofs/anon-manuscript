import TwistCompatibility.Genus2.Curves.Encoding
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace TwistCompatibility.Genus2.Curves

open Module Submodule
noncomputable section

def bits (n x : ℕ) : Fin n → ZMod 2 :=
  fun i => if x.testBit i.val then 1 else 0

def matrix (n : ℕ) (l : List ℕ) : Matrix (Fin l.length) (Fin n) (ZMod 2) :=
  Matrix.of fun i => bits n (l.get i)

def rowSpace (n : ℕ) (l : List ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  span (ZMod 2) (bits n '' {x | x ∈ l})

theorem bits_xor (n x y : ℕ) : bits n (x ^^^ y) = bits n x + bits n y := by
  funext i
  simp only [bits, Pi.add_apply, Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

theorem rowSpace_le {n : ℕ} {l : List ℕ} {S : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    rowSpace n l ≤ S ↔ ∀ x ∈ l, bits n x ∈ S := by
  simp [rowSpace, span_le, Set.subset_def]

theorem row_mem {n : ℕ} {l : List ℕ} {x : ℕ} (h : x ∈ l) : bits n x ∈ rowSpace n l :=
  rowSpace_le.mp le_rfl x h

theorem clear_eq (n x : ℕ) (l : List ℕ) :
    rowSpace n (x :: l) = rowSpace n (x :: l.map (clearPivot x)) := by
  apply le_antisymm
  · rw [rowSpace_le]
    intro y hy
    have hx : bits n x ∈ rowSpace n (x :: l.map (clearPivot x)) := row_mem (by simp)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    have hm : bits n (clearPivot x y) ∈ rowSpace n (x :: l.map (clearPivot x)) :=
      row_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem hy))
    unfold clearPivot at hm
    split at hm
    · rw [bits_xor] at hm
      have h := Submodule.sub_mem _ hm hx
      rw [add_sub_cancel_right] at h
      exact h
    · exact hm
  · rw [rowSpace_le]
    intro y hy
    have hx : bits n x ∈ rowSpace n (x :: l) := row_mem (by simp)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have hm : bits n z ∈ rowSpace n (x :: l) := row_mem (List.mem_cons_of_mem _ hz)
    unfold clearPivot
    split
    · rw [bits_xor]
      exact Submodule.add_mem _ hm hx
    · exact hm

theorem rowSpace_cons (n x : ℕ) (l : List ℕ) :
    rowSpace n (x :: l) = rowSpace n l ⊔ (ZMod 2) ∙ bits n x := by
  have h : {a | a ∈ x :: l} = insert x {a | a ∈ l} := by ext; simp
  rw [rowSpace, h, Set.image_insert_eq, span_insert, sup_comm, rowSpace]

theorem pivot_step (n x : ℕ) (l : List ℕ) (hx : x ≠ 0) (hb : x < 2^n) :
    finrank (ZMod 2) (rowSpace n (x :: l)) =
      1 + finrank (ZMod 2) (rowSpace n (l.map (clearPivot x))) := by
  let j : Fin n := ⟨x.log2, (Nat.log2_lt hx).mpr hb⟩
  let S := rowSpace n (l.map (clearPivot x))
  have hs : S ≤ LinearMap.ker (LinearMap.proj j : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
    rw [show S = _ from rfl, rowSpace_le]
    intro z hz
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
    change bits n (clearPivot x y) j = 0
    unfold clearPivot
    split <;> simp_all only [bits, j, Nat.testBit_xor, Nat.testBit_log2 hx,
      Bool.not_true, Bool.xor_true, Bool.false_eq_true, ↓reduceIte]
  have hv : bits n x j = 1 := by simp [bits, j, Nat.testBit_log2 hx]
  have hne : bits n x ≠ 0 := fun e => by simp [e] at hv
  have hnot : bits n x ∉ S := fun h =>
    one_ne_zero (hv.symm.trans (show bits n x j = 0 from hs h))
  have hd : Disjoint S ((ZMod 2) ∙ bits n x) := (disjoint_span_singleton' (s := S) hne).mpr hnot
  have h := S.finrank_sup_add_finrank_inf_eq ((ZMod 2) ∙ bits n x)
  rw [hd.eq_bot, finrank_bot, Nat.add_zero, finrank_span_singleton hne] at h
  rw [clear_eq, rowSpace_cons, h, Nat.add_comm]

theorem rank_span (n : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < 2^n) :
    rank l = finrank (ZMod 2) (rowSpace n l) := by
  unfold rank
  generalize he : l.length = m
  induction m generalizing l with
  | zero =>
    have hl := List.eq_nil_of_length_eq_zero he
    subst l
    have h0 : rowSpace n [] = ⊥ := le_bot_iff.mp (rowSpace_le.mpr (by simp))
    rw [h0, finrank_bot]
    rfl
  | succ m ih =>
    cases l with
    | nil => simp at he
    | cons x l =>
      simp only [List.length_cons, Nat.succ.injEq] at he
      rw [eliminate]
      by_cases hx : x = 0
      · subst x
        have h0 : bits n 0 = 0 := by ext; simp [bits]
        rw [ite_eq_left (by decide), rowSpace_cons, h0, span_zero_singleton, sup_bot_eq]
        exact ih l (by simpa using h) he
      · have hb := h x (by simp)
        rw [ite_eq_right (by simpa using hx), pivot_step n x l hx hb]
        congr 1
        apply ih
        · intro y hy
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
          have hz' := h z (List.mem_cons_of_mem _ hz)
          unfold clearPivot
          split
          · exact Nat.xor_lt_two_pow hz' hb
          · exact hz'
        · simpa

theorem rank_eq (n : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < 2^n) :
    rank l = (matrix n l).rank := by
  have hr : Set.range (matrix n l).row = bits n '' {x | x ∈ l} := by
    ext y
    change (∃ i, bits n (l.get i) = y) ↔ ∃ x, x ∈ l ∧ bits n x = y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_, List.get_mem l i, rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨i,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, hr, rank_span n l h]
  rfl

theorem nullity_eq (n : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x < 2^n) :
    n - rank l = finrank (ZMod 2) (LinearMap.ker (matrix n l).mulVecLin) := by
  rw [rank_eq n l h]
  have e := (matrix n l).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at e
  change (matrix n l).rank + _ = _ at e
  omega

end
end TwistCompatibility.Genus2.Curves
