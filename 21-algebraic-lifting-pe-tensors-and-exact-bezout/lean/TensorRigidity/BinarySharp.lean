import TensorRigidity.BinaryBall

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TensorRigidity.Binary
open Finset Matrix
open scoped Classical

variable {G J α : Type}

/-- The family supported on the constant words. -/
def pureDiagonal (J α : Type) :
    (α → ZMod 2) →ₗ[ZMod 2] ((Option J → α) → ZMod 2) where
  toFun t w := if ∀ k, w k = w none then t (w none) else 0
  map_add' t u := by
    funext w
    by_cases h : ∀ k, w k = w none <;> simp [h]
  map_smul' a t := by
    funext w
    by_cases h : ∀ k, w k = w none <;> simp [h]

theorem pureDiagonal_apply (t : α → ZMod 2) (w : Option J → α) :
    pureDiagonal J α t w = if ∀ k, w k = w none then t (w none) else 0 := rfl

theorem pureDiagonal_constant (t : α → ZMod 2) (i : α) :
    pureDiagonal J α t (fun _ => i) = t i := by
  simp [pureDiagonal_apply]

theorem pureDiagonal_invariant (G : Type) [Group G] [MulAction G (Option J)]
    (t : α → ZMod 2) : Invariant G (pureDiagonal J α t) := by
  intro g w
  rw [pureDiagonal_apply, pureDiagonal_apply]
  by_cases h : ∀ k, w k = w none
  · simp [h]
  · have hn : ¬ ∀ k, w (g • k) = w (g • none) := by
      intro he
      apply h
      intro k
      have hu (a : Option J) : w a = w (g • none) :=
        (congrArg w (smul_inv_smul g a)).symm.trans (he (g⁻¹ • a))
      exact (hu k).trans (hu none).symm
    rw [ite_eq_right hn, ite_eq_right h]

theorem flat_diagonal_entry (t : α → ZMod 2) (i : α) (w : J → α) :
    flat (pureDiagonal J α t) i w = if ∀ k, w k = i then t i else 0 := by
  simp [flat, pureDiagonal_apply, Option.forall]

variable [Fintype α] [Fintype J] [DecidableEq J]

/-- A nonempty tail provides one distinct constant column per label. -/
theorem pureDiagonal_rank (j : J) (t : α → ZMod 2) :
    (flat (pureDiagonal J α t)).rank = #{i | t i ≠ 0} := by
  let D := Matrix.of fun i (w : J → α) => if ∀ k, w k = i then (1 : ZMod 2) else 0
  have e : flat (pureDiagonal J α t) = diagonal t * D := by
    ext i w
    rw [flat_diagonal_entry, diagonal_mul]
    simp [D]
  have h : (flat (pureDiagonal J α t)).submatrix id (fun i _ => i) = diagonal t := by
    ext a b
    rw [submatrix_apply, flat_diagonal_entry, diagonal_apply]
    by_cases hab : a = b
    · simp [hab]
    · have hn : ¬ ∀ _ : J, b = a := fun hp => hab (hp j).symm
      simp [hn, hab]
  rw [← Fintype.card_subtype, ← rank_diagonal]
  apply Nat.le_antisymm
  · rw [e]
    exact rank_mul_le_left _ _
  · exact h ▸ (flat (pureDiagonal J α t)).rank_submatrix_le id (fun i _ => i)

def supportEquiv (α : Type) [Fintype α] : (α → ZMod 2) ≃ Finset α where
  toFun t := {i | t i ≠ 0}
  invFun s i := if i ∈ s then 1 else 0
  left_inv t := by
    funext i
    rcases bit (t i) with e|e <;> simp [e]
  right_inv s := by
    ext i
    by_cases h : i ∈ s <;> simp [h]

theorem pureDiagonal_count (j : J) (r : ℕ) :
    Nat.card {t // (flat (pureDiagonal J α t)).rank ≤ r} =
      ∑ k ∈ range (r+1), (Fintype.card α).choose k := by
  let S := (range (r+1)).biUnion (fun k => powersetCard k (univ : Finset α))
  have hm (s : Finset α) : s ∈ S ↔ s.card ≤ r := by
    simp [S, mem_powersetCard]
  have he (t : α → ZMod 2) :
      (flat (pureDiagonal J α t)).rank ≤ r ↔ supportEquiv α t ∈ S := by
    rw [hm, pureDiagonal_rank j]
    rfl
  have hd : (↑(range (r+1)) : Set ℕ).PairwiseDisjoint
      (fun k => powersetCard k (univ : Finset α)) := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun _ ha hb => hab ?_
    exact (mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2
  rw [Nat.card_congr (Equiv.subtypeEquiv (supportEquiv α) he), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  unfold S
  rw [card_biUnion hd]
  simp [card_powersetCard]

/-- Sharpness holds for every fixed transitive action of a 2-group.
The affine class includes the zero constant tensor. -/
theorem affine_maximum [Group G] [MulAction G (Option J)]
    [MulAction.IsPretransitive G (Option J)] (hG : IsPGroup 2 G) (j : J) (α : Type)
    [Fintype α] (r : ℕ) :
    IsGreatest {a : ℕ |
      ∃ (U : (α → ZMod 2) →ₗ[ZMod 2] ((Option J → α) → ZMod 2))
        (B : (Option J → α) → ZMod 2),
        (∀ t, Invariant G (U t + B)) ∧
        (∀ t i, (U t + B) (fun _ => i) = t i) ∧
        Nat.card {t // (flat (U t + B)).rank ≤ r} = a}
      (∑ k ∈ range (r+1), (Fintype.card α).choose k) := by
  constructor
  · refine ⟨pureDiagonal J α, 0, ?_, ?_, ?_⟩
    · intro t
      rw [add_zero]
      exact pureDiagonal_invariant G t
    · intro t i
      rw [add_zero, pureDiagonal_constant]
    · simp only [add_zero]
      exact pureDiagonal_count j r
  · rintro a ⟨U, B, hT, hd, rfl⟩
    exact affine_ball hG j U B hT hd r

end TensorRigidity.Binary
