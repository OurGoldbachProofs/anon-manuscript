import GracefulTreeLabelingAndDecompositions.GtlCliqueForcing
import GracefulTreeLabelingAndDecompositions.GtlEdgeCount
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {m : ℕ} {f : V → ℕ}

theorem no_long_ruler (b : 10 ≤ m) : ¬Graceful (⊤ : SimpleGraph V) m := by
  intro g
  obtain ⟨f,h,z,o,t⟩ := ruler_normalize g (by omega)
  obtain ⟨e,s,a⟩ := ruler_forced_two h b z o t
  obtain ⟨r,l,w⟩ := ruler_forced_four h b z o t
  obtain ⟨u,v,p,q,d,i⟩ := near_end h (d := 5) (by omega)
  have u₂ : u ≠ 2 := fun j => e (j ▸ p)
  have u₃ : u ≠ 3 := fun j => r (j ▸ p)
  have u₅ : u ≠ 5 := fun j => by
    have := ruler h z o w p (by omega) (by omega)
    omega
  have v₄ : v ≠ m-4 := fun j => l (j ▸ q)
  have v₁ : v ≠ m-1 := fun j => s (j ▸ q)
  have v₅ : v ≠ m-5 := fun j => by
    have := ruler h o w q a (by omega) (by omega)
    omega
  omega

theorem clique_obstruction {n : ℕ} (p : 5 ≤ n) :
    ¬ Graceful (⊤ : SimpleGraph (Fin n)) m := by
  rintro ⟨g,h⟩
  have c := h.edge_count
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin] at c
  have b : Nat.choose 5 2 ≤ Nat.choose n 2 := Nat.choose_le_choose 2 p
  exact no_long_ruler (m := m) (V := Fin n) (by rw [← c]; exact b) ⟨g,h⟩

theorem K5_not_graceful : ¬Graceful (⊤ : SimpleGraph (Fin 5)) 10 := clique_obstruction le_rfl

theorem K6_not_graceful : ¬Graceful (⊤ : SimpleGraph (Fin 6)) 15 := clique_obstruction (by decide)

end GracefulTreeLabelingAndDecompositions
