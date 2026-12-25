import TensorRigidity.PencilStar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix LinearMap Module

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable (J : Type*) [Fintype J] [DecidableEq J] [Nontrivial J]

/-- One pure tail for the centre and a different mixed tail for each leaf. -/
def pivot (i₀ : I) (j : J) (a : Option I) : J → Option I :=
  a.elim (fun _ => some i₀) (fun i k => if k = j then none else some i)

theorem pivot_entries (i₀ : I) (j : J) (L : I → K) (a b : Option I) :
    star J L b (pivot J i₀ j a) = if b = a then a.elim (L i₀) L else 0 := by
  by_cases he : b = a
  · subst b
    rw [ite_eq_left rfl]
    unfold star
    rw [Matrix.of_apply]
    cases a with
    | none =>
      rw [show (fun l : Option J => l.elim none (pivot J i₀ j none)) = edge J i₀ none by
        funext l
        cases l <;> simp [pivot, edge]]
      exact edge_value J L i₀ none
    | some i =>
      rw [show (fun l : Option J => l.elim (some i) (pivot J i₀ j (some i))) =
          edge J i (some j) by
        funext l
        cases l <;> simp [pivot, edge]]
      exact edge_value J L i (some j)
  rw [ite_eq_right he]
  unfold star
  rw [Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro k _
  apply ite_eq_right
  intro h
  apply he
  have h₀ := congrFun h none
  cases a with
  | none =>
    cases k with
    | none => simpa [edge] using h₀
    | some l =>
      have h' := congrFun h (some l)
      simp [edge, pivot] at h'
  | some a =>
    have hk : k = some j := by
      by_contra hk
      have h' := congrFun h (some j)
      simp [edge, pivot, Ne.symm hk] at h'
    subst k
    obtain ⟨l, hl⟩ := exists_ne j
    have h' := congrFun h (some l)
    simp [edge, pivot, hl] at h'
    simpa [edge, h'] using h₀

theorem star_rank [DecidableEq K] (L : I → K) (i₀ : I) (hi : L i₀ ≠ 0) :
    (star J L).rank = Fintype.card {a : Option I // a.elim (L i₀) L ≠ 0} := by
  let j : J := Classical.arbitrary J
  let D : Option I → K := fun a => a.elim (L i₀) L
  apply le_antisymm
  · rw [Fintype.card_subtype]
    apply Matrix.rank_le_card_of_support_subset
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    cases a with
    | none => exact hi
    | some i =>
      intro h
      change L i = 0 at h
      apply ha
      funext t
      change coefficient J L (fun l : Option J => l.elim (some i) t) = 0
      apply Finset.sum_eq_zero
      intro i' _
      apply Finset.sum_eq_zero
      intro k _
      split
      · rename_i h'
        have he := congrFun h' none
        cases k with
        | none => simp [edge] at he
        | some l => simp [edge] at he; exact he ▸ h
      · rfl
  have hd : (star J L).submatrix _root_.id (pivot J i₀ j) = Matrix.diagonal D := by
    ext b a
    rw [submatrix_apply, diagonal_apply, pivot_entries]
    by_cases h : b = a
    · subst b
      rfl
    simp [h]
  have he := (star J L).rank_submatrix_le _root_.id (pivot J i₀ j)
  rw [hd, Matrix.rank_diagonal] at he
  exact he

theorem star_full (L : I → K) [Nonempty I] (hi : ∀ i, L i ≠ 0) :
    (star J L).rank = Fintype.card I + 1 := by
  classical
  let i := Classical.arbitrary I
  rw [star_rank J L i (hi i), Fintype.card_subtype]
  have h : ∀ a : Option I, a.elim (L i) L ≠ 0 := by
    intro a
    cases a <;> simp [hi]
  simp [h]

theorem star_one_missing (L : I → K) [Nontrivial I]
    (b : I) (h : ∀ i, L i = 0 ↔ i = b) :
    (star J L).rank = Fintype.card I := by
  classical
  obtain ⟨i, hi⟩ := exists_ne b
  have hi' : L i ≠ 0 := mt (h i).mp hi
  rw [star_rank J L i hi', Fintype.card_subtype_compl (fun a : Option I => a.elim (L i) L = 0),
    Fintype.card_subtype]
  have he : Finset.univ.filter (fun a : Option I => a.elim (L i) L = 0) = ({some b} : Finset _) := by
    ext a
    cases a <;> simp [hi', h]
  rw [he, Finset.card_singleton, Fintype.card_option, Nat.add_sub_cancel]

end TensorRigidity.Pencil
