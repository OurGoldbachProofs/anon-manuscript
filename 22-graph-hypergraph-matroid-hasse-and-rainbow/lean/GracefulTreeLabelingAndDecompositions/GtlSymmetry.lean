import GracefulTreeLabelingAndDecompositions.GtlFanCover
import GracefulTreeLabelingAndDecompositions.GtlCaterpillar
import GracefulTreeLabelingAndDecompositions.GtlRelabel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}

-- Spherically symmetric rooted trees specified by the successive branching counts.
inductive RegularLevels : {V : Type} → SimpleGraph V → V → ℕ → Prop where
  | point : RegularLevels (⊥ : SimpleGraph Unit) () 0
  | layer {V : Type} [Fintype V] {G : SimpleGraph V} {a : V} {n : ℕ} (m : ℕ) :
      RegularLevels G a n → RegularLevels (bouquet G a (m+1)) none ((m+1)*(n+1))

theorem regular_root {x : V} (s : RegularLevels G x m) :
    G.IsTree ∧ ∃ v, IsGraceful G m v ∧ v x = 0 := by
  induction s with
  | point =>
    exact ⟨spine_tree Spine.start,_,point_alpha.toIsGraceful,rfl⟩
  | @layer V _ G a n m _ ih =>
    classical
    obtain ⟨t,g,r,z⟩ := ih
    obtain ⟨c⟩ := delta_color t
    obtain ⟨v,u,b⟩ := bouquet_zero r c z m
    have l := t.card_edgeFinset
    rw [r.edge_count] at l
    have j : Fintype.card (Option (Fin (m+1) × V)) = (m+1)*(n+1)+1 := by
      rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,l]
    exact ⟨u.tree j (bouquet_connected a _ t.connected),v,u,b⟩

theorem symmetrical_tree {a : W} (s : RegularLevels H a n) (e : G ≃g H) :
    ∃ u, IsGraceful G n u ∧ u (e.symm a) = 0 := by
  obtain ⟨_,g,r,z⟩ := regular_root s
  exact ⟨_,pull_graceful e r,by simpa using z⟩

end GracefulTreeLabelingAndDecompositions
