import ClassGroupRedeiLifting.Borders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace Artin
open Matrix Finset
abbrev F := ZMod 2
variable {I J : Type} [Fintype I]

def defect (B : Matrix I I F) := B + Bᵀ

theorem wall (B : Matrix I I F) : (defect B).rank ≤ 2*B.rank := by
  have h := Borders.subadd B Bᵀ
  rwa [rank_transpose,← two_mul] at h

theorem restriction (B : Matrix I I F) [Fintype J] (e : J → I) :
    (defect (B.submatrix e e)).rank ≤ 2*B.rank :=
  (wall _).trans (Nat.mul_le_mul_left _ (B.rank_submatrix_le e e))

variable [DecidableEq I]

def difference (B : Matrix I I F) (z : I → F) := B + diagonal z

omit [Fintype I] in
theorem fixed_defect (B : Matrix I I F) (z : I → F) :
    defect (difference B z) = defect B := by
  rw [defect,difference,transpose_add,diagonal_transpose,defect,add_add_add_comm]
  have h : diagonal z + diagonal z = 0 := by
    ext i j; exact CharTwo.add_self_eq_zero _
  rw [h,add_zero]

theorem raise (B : Matrix I I F) (s : Finset I) (x y : I → F) (r : ℕ)
    (hx : (difference B x).rank ≤ r) (hy : r ≤ (difference B y).rank)
    (out : ∀ i, i ∉ s → x i = y i) :
    ∃ z, (difference B z).rank = r := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have eq : x = y := funext fun i => out i (notMem_empty _)
    subst y; exact ⟨_,le_antisymm hx hy⟩
  | @insert i s hi ih =>
    let z := Function.update x i (y i)
    by_cases e : (difference B z).rank ≤ r
    · apply ih z e
      intro j hj
      by_cases a : j = i
      · simp [z,a]
      rw [show z j = x j from Function.update_of_ne a _ _]
      exact out j (by simp [a,hj])
    have eq : difference B z = difference B x +
        vecMulVec (Pi.single i (y i-x i)) (Pi.single i 1) := by
      ext j k
      by_cases a : j = i
      · subst j
        by_cases b : i = k
        · subst k; simp [difference,z,vecMulVec_apply]
        simp [difference,vecMulVec_apply,Ne.symm b,b]
      simp [difference,z,vecMulVec_apply,diagonal_apply,a]
    have h := Borders.edge_bound (difference B x) (Pi.single i (y i-x i)) (Pi.single i 1)
    rw [← eq] at h
    exact ⟨x,by omega⟩

/-- U and V are the two halves of a symplectic decomposition of the fixed defect.
The extension can be singular on an arbitrary complementary subspace. -/
theorem range_of_defect {h : ℕ} (U : Matrix I (Fin h) F) (V : Matrix (Fin h) I F)
    (exactRank : (defect (U*V)).rank = 2*h) (r : ℕ) :
    (∃ B, defect B = defect (U*V) ∧ B.rank = r) ↔ h ≤ r ∧ r ≤ Fintype.card I := by
  constructor
  · rintro ⟨B,g,rfl⟩
    have b := wall B
    rw [g,exactRank] at b
    exact ⟨by omega,rank_le_card_width _⟩
  rintro ⟨lo,hi⟩
  have small : (difference (U*V) 0).rank ≤ r := by
    simpa [difference] using ((rank_mul_le_left U V).trans (show U.rank ≤ h by simpa using rank_le_card_width U)).trans lo
  obtain ⟨y,_,hy⟩ := Borders.diagonal_bits (U*V)
  have big : r ≤ (difference (U*V) y).rank := by
    rw [difference,rank_of_det_ne_zero hy]
    exact hi
  obtain ⟨z,e⟩ := raise (U*V) univ 0 y r small big (by simp)
  exact ⟨_,fixed_defect _ z,e⟩

theorem asymmetric : ∃ B : Matrix (Fin 2) (Fin 2) F,
    B 0 1 ≠ B 1 0 ∧ B 0 0 ≠ 0 := by
  exact ⟨!![1,1;0,0],by decide⟩

/-- The infinite column consumes one rank if all other columns vanish. -/
theorem marked_limit {n : ℕ} (B : Matrix (Fin n) (Option (Fin n)) F)
    (i : Fin n) (yes : B i none = 1) : B.rank ≠ 0 := by
  let T : Matrix (Fin 1) (Fin 1) F := B.submatrix (fun _ => i) (fun _ => none)
  have h : T.det ≠ 0 := by simp [T,yes]
  have b : T.rank ≤ B.rank := B.rank_submatrix_le _ _
  rw [rank_of_det_ne_zero h,Fintype.card_fin] at b
  omega

end Artin

end ClassGroupRedeiLifting
