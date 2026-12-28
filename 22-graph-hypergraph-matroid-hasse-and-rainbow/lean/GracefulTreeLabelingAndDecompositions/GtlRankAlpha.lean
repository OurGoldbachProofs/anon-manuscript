import GracefulTreeLabelingAndDecompositions.GtlRanks
import GracefulTreeLabelingAndDecompositions.GtlEdgeCount
import GracefulTreeLabelingAndDecompositions.GtlPathAlpha

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def rankedLabel (m p : ℕ) (a : ℕ → ℕ) (i : Fin (m+1)) :=
  if i.val%2 = p%2 then a i else m-a i

variable {m p : ℕ} {a : ℕ → ℕ}

theorem ranked_sides (h : RankedPath (m+1) a) (i : Fin (m+1)) (hp : p ≤ m) :
    (i.val%2 = p%2 ↔ rankedLabel m p a i ≤ (m-p%2)/2) := by
  have := h.bound i i.isLt
  unfold rankedLabel
  split <;> omega

theorem ranked_inj (h : RankedPath (m+1) a) : Function.Injective (rankedLabel m p a) := by
  intro i j e
  have := h.bound i i.isLt
  have := h.bound j j.isLt
  unfold rankedLabel at e
  split_ifs at e <;> apply Fin.ext <;> apply h.inj _ _ i.isLt j.isLt <;> omega

theorem ranked_cover (h : RankedPath (m+1) a) :
    Covers (SimpleGraph.pathGraph (m+1)) m (rankedLabel m p a) := by
  intro d t w
  obtain ⟨i,b,e⟩ := h.cover (m-d) (by omega)
  have := h.bound i (by omega)
  have := h.bound (i+1) b
  refine ⟨⟨i,by omega⟩,⟨i+1,b⟩,SimpleGraph.pathGraph_adj.mpr (.inl rfl),?_⟩
  dsimp only [rankedLabel,gap]
  split_ifs <;> omega

theorem ranked_alpha (h : RankedPath (m+1) a) (p : ℕ) (hp : p ≤ m) :
    IsAlpha (SimpleGraph.pathGraph (m+1)) m ((m-p%2)/2) (rankedLabel m p a) := by
  have t := (path_alpha m).toIsGraceful
  refine ⟨graceful_of_cover t.edge_count ?_ (ranked_inj h) (ranked_cover h),by omega,?_⟩
  · intro x
    have := h.bound x x.isLt
    unfold rankedLabel
    split <;> omega
  · intro x y e
    have := ranked_sides (p := p) h x hp
    have := ranked_sides (p := p) h y hp
    rw [SimpleGraph.pathGraph_adj] at e
    omega

end GracefulTreeLabelingAndDecompositions
