import GracefulTreeLabelingAndDecompositions.GtlLabels
import Mathlib.Combinatorics.SimpleGraph.Star

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

theorem star_alpha {r : V} (i : Function.Injective f) (b : ∀ x, f x ≤ m)
    (z : f r = 0) (onto : ∀ d, d ≤ m → ∃ x, f x = d) :
    IsAlpha (SimpleGraph.starGraph r) m 0 f where
  bound := b
  inj := i
  covers := by
    intro d a e
    obtain ⟨x,h⟩ := onto d e
    have l : r ≠ x := fun t => by subst x; omega
    exact ⟨r,x,SimpleGraph.starGraph_adj.mpr ⟨l,Or.inl rfl⟩,by unfold gap; omega⟩
  unique := by
    intro x y u v a e s
    obtain ⟨_,hx|hy⟩ := SimpleGraph.starGraph_adj.mp a <;>
      obtain ⟨_,hu|hv⟩ := SimpleGraph.starGraph_adj.mp e <;> subst_vars <;> unfold gap at s
    · exact Or.inl ⟨rfl,i (by omega)⟩
    · exact Or.inr ⟨rfl,i (by omega)⟩
    · exact Or.inr ⟨i (by omega),rfl⟩
    · exact Or.inl ⟨i (by omega),rfl⟩
  cut := Nat.zero_le _
  cross := by
    intro x y a
    have := i.ne a.ne
    rcases (SimpleGraph.starGraph_adj.mp a).2 with t | t <;> subst_vars <;> omega

theorem fin_star (n : ℕ) : IsAlpha (SimpleGraph.starGraph (0 : Fin (n+1))) n 0 Fin.val :=
  star_alpha Fin.val_injective (fun x => by omega) rfl
    (fun d e => ⟨⟨d,by omega⟩,rfl⟩)

end GracefulTreeLabelingAndDecompositions
