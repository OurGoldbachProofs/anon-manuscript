module
public import SymmetricTableauxAndCodingBounds.TabGrowth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section

namespace SymmetricTableauxAndCodingBounds.Tableau

open Finset

variable {m n : ℕ} (T : Pair m n)

/-- Start on the bottom and right boundaries and process the boxes in
reverse order. The arguments count steps up and to the left. -/
noncomputable def reverseGrid : ℕ → ℕ → Shape
  | 0 => fun y => T.2.1.step (n-y)
  | x+1 => fun y => Nat.rec (T.2.2.step (m-(x+1))) (fun u right =>
      unbump right (reverseGrid x (u+1)) (reverseGrid x u)) y

def back (i j : ℕ) : Shape := reverseGrid T (m-i) (n-j)

lemma back_bottom {j : ℕ} (hj : j ≤ n) : back T m j = T.2.1.step j := by
  unfold back
  simp only [Nat.sub_self, reverseGrid, Nat.sub_sub_self hj]

lemma back_right {i : ℕ} (hi : i ≤ m) : back T i n = T.2.2.step i := by
  unfold back
  rw [Nat.sub_self]
  generalize he : m - i = x
  cases x with
  | zero =>
    simp only [reverseGrid, Nat.sub_zero, T.2.1.stop _ le_rfl, T.2.2.stop i (by omega)]
  | succ x =>
    change T.2.2.step (m-(x+1)) = _
    rw [show m - (x+1) = i by omega]

lemma back_step {i j : ℕ} (hi : i < m) (hj : j < n) :
    back T i j = unbump (back T i (j+1)) (back T (i+1) j) (back T (i+1) (j+1)) := by
  unfold back
  rw [show m - i = (m-(i+1))+1 by omega, show n - j = (n-(j+1))+1 by omega]
  rfl

lemma back_strip {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    (i < m → Strip (back T i j) (back T (i+1) j)) ∧
    (j < n → Strip (back T i j) (back T i (j+1))) := by
  induction hi using Nat.decreasingInduction generalizing j with
  | self =>
    refine ⟨fun h => False.elim (h.false), fun h => ?_⟩
    rw [back_bottom T hj, back_bottom T h]
    exact T.2.1.grow _
  | of_succ i hi ih =>
    induction hj using Nat.decreasingInduction with
    | self =>
      refine ⟨fun _ => ?_, fun h => False.elim (h.false)⟩
      rw [back_right T hi.le, back_right T hi]
      exact T.2.2.grow _
    | of_succ j hj jh =>
      obtain ⟨s,t⟩ := unbump_strips (jh.1 hi) ((ih hj.le).2 hj)
      rw [back_step T hi hj]
      exact ⟨fun _ => t, fun _ => s⟩

lemma back_top {j : ℕ} (hj : j ≤ n) : back T 0 j = 0 := by
  induction hj using Nat.decreasingInduction with
  | self => rw [back_right T (Nat.zero_le _), T.2.2.start]
  | of_succ j hj ih =>
    have := (back_strip T (Nat.zero_le _) hj.le).2 hj
    rw [ih] at this
    exact this.zero

lemma back_left {i : ℕ} (hi : i ≤ m) : back T i 0 = 0 := by
  induction hi using Nat.decreasingInduction with
  | self => rw [back_bottom T (Nat.zero_le _), T.2.1.start]
  | of_succ i hi ih =>
    have := (back_strip T hi.le (Nat.zero_le _)).1 hi
    rw [ih] at this
    exact this.zero

def delete (i : Fin m) (j : Fin n) : ℕ :=
  ejected (back T i (j.val+1)) (back T (i.val+1) j) (back T (i.val+1) (j.val+1))

lemma grid_delete {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    grid (pad (delete T)) i j = back T i j := by
  induction i generalizing j with
  | zero => rw [grid_zero, back_top T hj]
  | succ i ih =>
    induction j with
    | zero => rw [grid_zero', back_left T hi]
    | succ j jh =>
      rw [grid_step, ih (Nat.le_of_succ_le hi) (Nat.le_of_succ_le hj),
        ih (Nat.le_of_succ_le hi) hj, jh (Nat.le_of_succ_le hj)]
      rw [pad, dite_eq_left (show i < m from hi), dite_eq_left (show j < n from hj)]
      rw [back_step T hi hj]
      exact bump_unbump ((back_strip T (Nat.le_of_succ_le hi) hj).1 hi)
        ((back_strip T hi (Nat.le_of_succ_le hj)).2 hj)

theorem insert_delete : insert (delete T) = T := by
  apply pair_ext
  · intro j hj
    rw [insert_P _ hj, grid_delete T le_rfl hj, back_bottom T hj]
  · intro i hi
    rw [insert_Q _ hi, grid_delete T hi le_rfl, back_right T hi]

variable (B : Fin m → Fin n → ℕ)

lemma back_insert {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    back (insert B) i j = grid (pad B) i j := by
  induction hi using Nat.decreasingInduction generalizing j with
  | self => rw [back_bottom _ hj, insert_P _ hj]
  | of_succ i hi ih =>
    induction hj using Nat.decreasingInduction with
    | self => rw [back_right _ hi.le, insert_Q _ hi.le]
    | of_succ j hj jh =>
      rw [back_step _ hi hj, jh, ih hj.le, ih hj, grid_step (i := i) (j := j)]
      exact unbump_bump (grid_strip _ i j).2 (grid_strip _ i j).1 _

theorem delete_insert : delete (insert B) = B := by
  funext i j
  rw [delete, back_insert B i.isLt.le j.isLt, back_insert B i.isLt j.isLt.le,
    back_insert B i.isLt j.isLt, grid_step (i := i.val) (j := j.val), ejected_bump]
  simp [pad]

/-- Robinson–Schensted–Knuth as a constructive, content-preserving equivalence. -/
def rsk (m n : ℕ) : (Fin m → Fin n → ℕ) ≃ Pair m n :=
  ⟨insert, delete, delete_insert, insert_delete⟩

lemma pad_transpose : pad (fun x y => B y x) = fun i j => pad B j i := by
  funext i j
  unfold pad
  split_ifs <;> rfl

def exchange : Pair n m := ⟨T.1, T.2.2, T.2.1⟩

theorem rsk_transpose : insert (fun x y => B y x) = exchange (insert B) := by
  apply pair_ext
  · intro i hi
    rw [insert_P _ hi, pad_transpose, grid_swap]
    exact (insert_Q B hi).symm
  · intro j hj
    rw [insert_Q _ hj, pad_transpose, grid_swap]
    exact (insert_P B hj).symm

end SymmetricTableauxAndCodingBounds.Tableau
