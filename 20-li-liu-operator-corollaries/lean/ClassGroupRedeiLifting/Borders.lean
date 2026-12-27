import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Borders
open Matrix Finset
variable {K I J : Type} [Field K] [Fintype I]

theorem subadd (A B : Matrix J I K) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem edge_bound (A : Matrix J I K) (u : J → K) (v : I → K) :
    (A + vecMulVec u v).rank ≤ A.rank + 1 :=
  (subadd _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)

/-- Deleting the distinguished column loses no rank. -/
def close (B : Matrix J I K) : Matrix J (Option I) K :=
  Matrix.of fun i j => match j with
    | some k => B i k
    | none => -∑ k, B i k

theorem zero_sums (B : Matrix J I K) (j : J) : ∑ i, close B j i = 0 := by
  simp [Fintype.sum_option, close]

theorem close_rank (B : Matrix J I K) : (close B).rank = B.rank := by
  classical
  have eq : close B = B * close (1 : Matrix I I K) := by
    ext i j
    cases j with
    | none => rw [Matrix.mul_apply]; simp [close,Matrix.one_apply]
    | some j => rw [Matrix.mul_apply]; simp [close,Matrix.one_apply]
  exact le_antisymm (eq ▸ rank_mul_le_left _ _) ((close B).rank_submatrix_le id some)

variable [DecidableEq I]

/-- An independent diagonal choice works even in characteristic two. -/
def partiallySet (A : Matrix I I K) (S : Finset I) (z : I → K) : Matrix I I K :=
  Matrix.of fun i j => if i ∈ S then (A + diagonal z) i j else (1 : Matrix I I K) i j

theorem diagonal_bits_aux (A : Matrix I I K) (S : Finset I) :
    ∃ z : I → K, (∀ i, z i = 0 ∨ z i = 1) ∧ (partiallySet A S z).det ≠ 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => Or.inl rfl, ?_⟩
    rw [show partiallySet A ∅ 0 = 1 by ext; simp [partiallySet], det_one]
    exact one_ne_zero
  | @insert i S hi ih =>
    obtain ⟨z,bits,good⟩ := ih
    let M := partiallySet A S z
    have det (x : K) :
        (partiallySet A (insert i S) (Function.update z i x)).det =
        (M.updateRow i (A i)).det + x*M.det := by
      have h : partiallySet A (insert i S) (Function.update z i x) =
          M.updateRow i (A i + x • M i) := by
        ext j k
        by_cases hj : j = i
        · subst j
          rw [updateRow_self]
          by_cases e : i = k
          · subst k; simp [M,partiallySet,hi]
          simp [M,partiallySet,hi,diagonal_apply,Matrix.one_apply,e]
        rw [updateRow_ne hj]
        simp [partiallySet,M,hj,diagonal_apply,Function.update_of_ne]
      rw [h,det_updateRow_add,det_updateRow_smul,updateRow_eq_self]
    have bz (x : K) (hx : x = 0 ∨ x = 1) (j : I) :
        Function.update z i x j = 0 ∨ Function.update z i x j = 1 := by
      by_cases h : j = i
      · simpa [h] using hx
      simpa [Function.update_of_ne h] using bits j
    by_cases h : (M.updateRow i (A i)).det = 0
    · exact ⟨_,bz 1 (Or.inr rfl),by rw [det,h,one_mul,zero_add]; exact good⟩
    exact ⟨_,bz 0 (Or.inl rfl),by rw [det,zero_mul,add_zero]; exact h⟩

theorem diagonal_bits (A : Matrix I I K) :
    ∃ z : I → K, (∀ i, z i = 0 ∨ z i = 1) ∧ (A + diagonal z).det ≠ 0 := by
  obtain ⟨z,h,g⟩ := diagonal_bits_aux A univ
  exact ⟨z,h,by rwa [show A + diagonal z = partiallySet A univ z by ext; simp [partiallySet]]⟩

/-- The old diagonal is selected by the incident edges. The last row can have
a reciprocity offset, a constant dyadic entry or independent directed data. -/
def star (A : Matrix I I K) (f : I → K → K) (z : I → K) : Matrix (Option I) I K :=
  Matrix.of fun i j => match i with
    | some k => (A + diagonal z) k j
    | none => f j (z j)

theorem step (A : Matrix I I K) (f : I → K → K) (x y : I → K) (i : I)
    (h : ∀ j, j ≠ i → x j = y j) :
    (star A f y).rank ≤ (star A f x).rank + 1 := by
  let u := fun j => star A f y j i - star A f x j i
  have e : star A f y = star A f x + vecMulVec u (Pi.single i 1) := by
    ext j k
    by_cases hk : k = i
    · subst k
      simp [u,vecMulVec_apply]
    cases j with
    | none => simp [star,vecMulVec_apply,Pi.single_eq_of_ne hk,h k hk]
    | some j =>
      by_cases e : j = k
      · subst j; simp [star,vecMulVec_apply,Pi.single_eq_of_ne hk,h k hk]
      simp [star,vecMulVec_apply,Pi.single_eq_of_ne hk,diagonal_apply,e]
  exact e ▸ edge_bound _ _ _

theorem intermediate (A : Matrix I I K) (f : I → K → K) (r : ℕ) (S : Finset I)
    (x y : I → K) (hx : (star A f x).rank ≤ r) (hy : r ≤ (star A f y).rank)
    (out : ∀ i, i ∉ S → x i = y i) :
    ∃ z, (star A f z).rank = r ∧ ∀ i, z i = x i ∨ z i = y i := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have h : x = y := funext fun i => out i (notMem_empty _)
    subst y
    exact ⟨x,le_antisymm hx hy,fun _ => Or.inl rfl⟩
  | @insert i S hi ih =>
    let w := Function.update x i (y i)
    have e : ∀ j, j ≠ i → x j = w j := fun j hj => (Function.update_of_ne hj _ _).symm
    by_cases b : (star A f w).rank ≤ r
    · obtain ⟨z,g,v⟩ := ih w b (by
        intro j hj
        by_cases h : j = i
        · simp [w,h]
        rw [← e j h]
        exact out j (by simp [h,hj]))
      refine ⟨z,g,fun j => ?_⟩
      rcases v j with h|h
      · by_cases a : j = i
        · right; simpa [w,a] using h
        left; exact h.trans (e j a).symm
      exact Or.inr h
    have m := step A f x w i e
    exact ⟨x,by omega,fun _ => Or.inl rfl⟩

/-- No gaps between the least possible rank and the width. -/
theorem spectrum (A : Matrix I I K) (f : I → K → K) (r : ℕ) :
    (∃ z, (close (star A f z)).rank = r) ↔
      r ≤ Fintype.card I ∧ ∃ x, (star A f x).rank ≤ r := by
  simp only [close_rank]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨rank_le_card_width _,z,le_rfl⟩
  rintro ⟨hr,x,hx⟩
  obtain ⟨y,_,hy⟩ := diagonal_bits A
  have g : r ≤ (star A f y).rank := by
    have b := (star A f y).rank_submatrix_le some id
    change (A + diagonal y).rank ≤ _ at b
    rw [rank_of_det_ne_zero hy] at b
    exact hr.trans b
  obtain ⟨z,e,_⟩ := intermediate A f r univ x y hx g (by simp)
  exact ⟨z,e⟩

end Borders

end ClassGroupRedeiLifting
