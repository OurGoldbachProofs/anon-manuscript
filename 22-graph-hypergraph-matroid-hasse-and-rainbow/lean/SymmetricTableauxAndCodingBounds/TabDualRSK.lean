module
public import SymmetricTableauxAndCodingBounds.TabDualGrowth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {m n : ℕ} (T : DualPair m n)

/-- Start on the bottom and right boundaries and process the boxes in
reverse order. The arguments count steps up and to the left. -/
noncomputable def dualReverse : ℕ → ℕ → Shape
  | 0 => fun y => T.2.1.step (n-y)
  | x+1 => fun y => Nat.rec (T.2.2.step (m-(x+1))) (fun u right =>
      dualUnbump right (dualReverse x (u+1)) (dualReverse x u)) y

noncomputable def dualBack (i j : ℕ) : Shape := dualReverse T (m-i) (n-j)

lemma dualBack_bottom {j : ℕ} (hj : j ≤ n) : dualBack T m j = T.2.1.step j := by
  unfold dualBack
  simp only [Nat.sub_self, dualReverse, Nat.sub_sub_self hj]

lemma dualBack_right {i : ℕ} (hi : i ≤ m) : dualBack T i n = T.2.2.step i := by
  unfold dualBack
  rw [Nat.sub_self]
  generalize he : m - i = x
  cases x with
  | zero =>
    simp only [dualReverse, Nat.sub_zero, T.2.1.stop _ le_rfl, T.2.2.stop i (by omega)]
  | succ x =>
    change T.2.2.step (m-(x+1)) = _
    rw [show m - (x+1) = i by omega]

lemma dualBack_step {i j : ℕ} (hi : i < m) (hj : j < n) :
    dualBack T i j = dualUnbump (dualBack T i (j+1)) (dualBack T (i+1) j) (dualBack T (i+1) (j+1)) := by
  unfold dualBack
  rw [show m - i = (m-(i+1))+1 by omega, show n - j = (n-(j+1))+1 by omega]
  rfl

lemma dualBack_strip {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    (i < m → Vert (dualBack T i j) (dualBack T (i+1) j)) ∧
    (j < n → Strip (dualBack T i j) (dualBack T i (j+1))) := by
  induction hi using Nat.decreasingInduction generalizing j with
  | self =>
    refine ⟨fun h => False.elim (h.false), fun h => ?_⟩
    rw [dualBack_bottom T hj, dualBack_bottom T h]
    exact T.2.1.grow _
  | of_succ i hi ih =>
    induction hj using Nat.decreasingInduction with
    | self =>
      refine ⟨fun _ => ?_, fun h => False.elim (h.false)⟩
      rw [dualBack_right T hi.le, dualBack_right T hi]
      exact T.2.2.grow _
    | of_succ j hj jh =>
      obtain ⟨s,t⟩ := dualUnbump_strips (jh.1 hi) ((ih hj.le).2 hj)
      rw [dualBack_step T hi hj]
      exact ⟨fun _ => t, fun _ => s⟩

lemma dualBack_top {j : ℕ} (hj : j ≤ n) : dualBack T 0 j = 0 := by
  induction hj using Nat.decreasingInduction with
  | self => rw [dualBack_right T (Nat.zero_le _), T.2.2.start]
  | of_succ j hj ih =>
    have := (dualBack_strip T (Nat.zero_le _) hj.le).2 hj
    rw [ih] at this
    exact this.zero

lemma dualBack_left {i : ℕ} (hi : i ≤ m) : dualBack T i 0 = 0 := by
  induction hi using Nat.decreasingInduction with
  | self => rw [dualBack_bottom T (Nat.zero_le _), T.2.1.start]
  | of_succ i hi ih =>
    have := (dualBack_strip T hi.le (Nat.zero_le _)).1 hi
    rw [ih] at this
    exact this.zero

noncomputable def dualDelete (i : Fin m) (j : Fin n) : Fin 2 :=
  ⟨readBit (dualBack T i (j.val+1)) (dualBack T (i.val+1) j)
    (dualBack T (i.val+1) (j.val+1)) 0,
    Nat.lt_succ_of_le (readBit_le ((dualBack_strip T i.isLt.le (show j.val+1 ≤ n from j.isLt)).1 i.isLt)
      (dualBack T (i.val+1) j) 0)⟩

lemma dualDelete_val (i : Fin m) (j : Fin n) : (dualDelete T i j).val =
    readBit (dualBack T i (j.val+1)) (dualBack T (i.val+1) j)
      (dualBack T (i.val+1) (j.val+1)) 0 := rfl

lemma dualGrid_dualDelete {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    dualGrid (dualDelete T) i j = dualBack T i j := by
  induction i generalizing j with
  | zero => rw [dualGrid_zero, dualBack_top T hj]
  | succ i ih =>
    induction j with
    | zero => rw [dualGrid_zero', dualBack_left T hi]
    | succ j jh =>
      rw [dualGrid_step, ih (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj),
        ih (Nat.le_of_succ_le hi) hj, jh (Nat.le_of_succ_le hj)]
      rw [bit, pad, dite_eq_left (show i < m from hi), dite_eq_left (show j < n from hj)]
      rw [dualBack_step T hi hj]
      exact dualBump_unbump ((dualBack_strip T (Nat.le_of_succ_le hi) hj).1 hi)
        ((dualBack_strip T hi (Nat.le_of_succ_le hj)).2 hj)

theorem dualInsert_dualDelete : dualInsert (dualDelete T) = T := by
  apply dual_ext
  · intro j hj
    rw [dualInsert_P _ hj, dualGrid_dualDelete T le_rfl hj, dualBack_bottom T hj]
  · intro i hi
    rw [dualInsert_Q _ hi, dualGrid_dualDelete T hi le_rfl, dualBack_right T hi]

variable (B : Fin m → Fin n → Fin 2)

lemma dualBack_dualInsert {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    dualBack (dualInsert B) i j = dualGrid B i j := by
  induction hi using Nat.decreasingInduction generalizing j with
  | self => rw [dualBack_bottom _ hj, dualInsert_P _ hj]
  | of_succ i hi ih =>
    induction hj using Nat.decreasingInduction with
    | self => rw [dualBack_right _ hi.le, dualInsert_Q _ hi.le]
    | of_succ j hj jh =>
      rw [dualBack_step _ hi hj, jh, ih hj.le, ih hj, dualGrid_step (i := i) (j := j)]
      exact dualUnbump_bump (dualGrid_strip _ i j).2 (dualGrid_strip _ i j).1 _

theorem dualDelete_dualInsert : dualDelete (dualInsert B) = B := by
  funext i j
  apply Fin.ext
  rw [dualDelete_val, dualBack_dualInsert B i.isLt.le j.isLt, dualBack_dualInsert B i.isLt j.isLt.le,
    dualBack_dualInsert B i.isLt j.isLt, dualGrid_step (i := i.val) (j := j.val), readBit_bump (dualGrid_strip B i j).1]
  simp [carry, bit, pad]

/-- Dual Robinson–Schensted–Knuth as a content-preserving equivalence. -/
noncomputable def dualRsk (m n : ℕ) : (Fin m → Fin n → Fin 2) ≃ DualPair m n :=
  ⟨dualInsert, dualDelete, dualDelete_dualInsert, dualInsert_dualDelete⟩


end SymmetricTableauxAndCodingBounds.Tableau
