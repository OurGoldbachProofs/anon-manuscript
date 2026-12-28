import GracefulTreeLabelingAndDecompositions.GtlRanksAfterJoin
import GracefulTreeLabelingAndDecompositions.GtlStars

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

def tip (r s : ℕ) : Fin (r+s+2) := ⟨r+1,by omega⟩

def nextStar (G : SimpleGraph V) (a : V) (r s : ℕ) :=
  bridge G (SimpleGraph.starGraph (0 : Fin (r+s+2))) a (tip r s)

theorem star_step [Fintype V] {a : V} {r : ℕ} (h : IsGraceful G m f) (e : f a = r)
    (s : ℕ) :
    ∃ t, IsGraceful (nextStar G a r s) (m+(r+s+1)+1) t ∧ t (Sum.inr (tip r s)) = s := by
  have p : (tip r s).val = 0+1+f a := by simp only [tip]; omega
  have q := marked_join h (fin_star (r+s+1)) p
  refine ⟨_,q.complemented,?_⟩
  rw [exit_high (by simp [tip])]
  simp only [tip]
  omega

theorem star_seed (r s : ℕ) :
    ∃ t, IsGraceful (SimpleGraph.starGraph (0 : Fin (r+s+2))) (r+s+1) t ∧
      t (tip r s) = s :=
  ⟨_,(fin_star (r+s+1)).toIsGraceful.complemented,by simp only [tip,complement]; omega⟩

end GracefulTreeLabelingAndDecompositions
