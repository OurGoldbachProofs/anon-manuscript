import GracefulTreeLabelingAndDecompositions.GtlStars
import GracefulTreeLabelingAndDecompositions.GtlPathAlpha
import GracefulTreeLabelingAndDecompositions.GtlReplication
import GracefulTreeLabelingAndDecompositions.GtlFanCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

-- A common leaf, not the center, is used as the socket in each star.
def firecracker (m n : ℕ) :=
  delta (SimpleGraph.pathGraph (m+1)) (SimpleGraph.starGraph (0 : Fin (n+2)))
    (fun _ => Fin.last (n+1))

def banana (m n : ℕ) :=
  bouquet (SimpleGraph.starGraph (0 : Fin (n+2))) (Fin.last (n+1)) (m+1)

theorem hub_color (n : ℕ) :
    Nonempty ((SimpleGraph.starGraph (0 : Fin (n+2))).Coloring (Fin 2)) := by
  refine ⟨⟨fun x => if x = 0 then 0 else 1,?_⟩⟩
  intro x y a
  obtain ⟨l,h⟩ := SimpleGraph.starGraph_adj.mp a
  rw [SimpleGraph.completeGraph_eq_top,SimpleGraph.top_adj]
  dsimp
  split_ifs <;> grind

theorem uniform_firecracker (m n : ℕ) : Graceful (firecracker m n) (m+(m+1)*(n+1)) := by
  obtain ⟨c⟩ := hub_color n
  exact ⟨_,generalized_delta (path_alpha m).toIsGraceful (fin_star (n+1)).toIsGraceful
    (Fintype.card_fin _) c _⟩

theorem uniform_banana (m n : ℕ) :
    ∃ f, IsGraceful (banana m n) ((m+1)*(n+2)) f ∧ f none = 0 := by
  obtain ⟨c⟩ := hub_color n
  exact bouquet_zero (fin_star (n+1)).toIsGraceful.complemented c
    (a := Fin.last (n+1)) (Nat.sub_self _) m

end GracefulTreeLabelingAndDecompositions
