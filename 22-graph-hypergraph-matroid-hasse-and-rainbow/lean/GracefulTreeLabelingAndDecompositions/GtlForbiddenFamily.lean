import GracefulTreeLabelingAndDecompositions.GtlRootPeel
import GracefulTreeLabelingAndDecompositions.GtlRootBarrier
import GracefulTreeLabelingAndDecompositions.GtlLeafAlpha

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

-- Adding a path at a forbidden root transfers the obstruction to the far end.
theorem extend_obstruction [Fintype V] (a : V) (t : G.IsTree) (c : Fintype.card V = m+1)
    (p : ¬RootZero G a m) (n : ℕ) :
    ∃ (W : Type) (H : SimpleGraph W) (x : W), H.IsTree ∧ Nat.card W = m+n+1 ∧
      ¬RootZero H x (m+n) := by
  induction n generalizing V m with
  | zero => exact ⟨V,G,a,t,Nat.card_eq_fintype_card.trans c,p⟩
  | succ n ih =>
    obtain ⟨W,H,x,s,b,r⟩ :=
      ih none (leaf_tree t a) (by rw [Fintype.card_option,c]) (mt (root_peel G a m).mp p)
    rw [show m+n.succ = m+1+n by omega]
    exact ⟨W,H,x,s,b,r⟩

theorem forbidden_every_order (n : ℕ) :
    ∃ (W : Type) (H : SimpleGraph W) (x : W), H.IsTree ∧ Nat.card W = n+6 ∧
      ∀ g, IsGraceful H (n+5) g → g x ≠ 0 ∧ g x ≠ n+5 := by
  have p : ¬RootZero broom 3 5 := fun ⟨_,h,e⟩ => broom_no_zero h e
  obtain ⟨W,H,x,t,b,r⟩ := extend_obstruction 3 broom_tree (by decide) p n
  rw [Nat.add_comm 5 n] at b r
  refine ⟨W,H,x,t,b,?_⟩
  intro g h
  exact ⟨fun e => r ⟨_,h,e⟩,fun e => r ⟨_,h.complemented,by simp [complement,e]⟩⟩

end GracefulTreeLabelingAndDecompositions
