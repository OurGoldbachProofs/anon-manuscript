import GracefulTreeLabelingAndDecompositions.GtlLeafAlpha
import GracefulTreeLabelingAndDecompositions.GtlSmallCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

-- Grow a spine from its current end. Each new leaf either remains a leaf
-- or is designated as the next end. Zero pendant counts are allowed.
inductive Spine : {V : Type} → SimpleGraph V → V → ℕ → Prop where
  | start : Spine (⊥ : SimpleGraph Unit) () 0
  | stay {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {n : ℕ} :
      Spine G x n → Spine (addLeaf G x) (some x) (n+1)
  | advance {V : Type} [Fintype V] {G : SimpleGraph V} {x : V} {n : ℕ} :
      Spine G x n → Spine (addLeaf G x) none (n+1)

theorem point_alpha : IsAlpha (⊥ : SimpleGraph Unit) 0 0 (fun _ => 0) := by
  refine ⟨?_,le_rfl,?_⟩
  · apply graceful_of_finite <;> decide
  · intro x y a
    exact a.elim

theorem spine_alpha {a : V} (s : Spine G a m) :
    ∃ k g, IsAlpha G m k g ∧ g a = 0 := by
  induction s with
  | start => exact ⟨_,_,point_alpha,rfl⟩
  | stay _ t =>
    obtain ⟨_,_,h,z⟩ := t
    exact ⟨_,_,leaf_alpha h z,z⟩
  | advance _ t =>
    obtain ⟨_,_,h,z⟩ := t
    exact ⟨_,_,(leaf_alpha h z).complemented,by simp [complement,extend]⟩

theorem spine_tree {a : V} (s : Spine G a m) : G.IsTree := by
  induction s with
  | start =>
    exact point_alpha.toIsGraceful.tree (by decide)
      (SimpleGraph.Connected.mk fun _ _ => SimpleGraph.Reachable.refl ())
  | stay _ t => exact leaf_tree t _
  | advance _ t => exact leaf_tree t _

end GracefulTreeLabelingAndDecompositions
