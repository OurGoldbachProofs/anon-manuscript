import CaccettaHaggkvistFlagAlgebraSystems.ChcIndFeedback
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

namespace Square

/-- Four equal bags in cyclic order. Within each bag all arcs increase. -/
abbrev Vertex (n : ℕ) := Fin 4 × Fin n

variable {n : ℕ}

def arc (u v : Vertex n) : Prop :=
  v.1.val = (u.1.val+1)%4 ∨ u.1 = v.1 ∧ u.2 < v.2

theorem oriented (n : ℕ) : Oriented (arc (n := n)) := by
  intro u v h h'
  unfold arc at h h'
  omega

theorem triangle_free (n : ℕ) : ¬ Triangle (arc (n := n)) := by
  rintro ⟨u,v,w,p,q,r⟩
  unfold arc at p q r
  omega

def opposite (i : Fin 4) : Fin 4 := ⟨(i.val+2)%4,by omega⟩

theorem gap_iff (u v : Vertex n) : CSS.gap arc u v ↔ v.1 = opposite u.1 := by
  unfold CSS.gap arc opposite
  constructor
  · rintro ⟨hne,h,h'⟩
    apply Fin.ext
    dsimp
    by_contra he
    exact hne (Prod.ext (by omega) (by omega))
  · intro e
    have he := congrArg Fin.val e
    dsimp at he
    refine ⟨fun eq => ?_,by omega,by omega⟩
    subst v
    omega

theorem missing_card (u : Vertex n) :
    (missing arc Finset.univ u).card = n := by
  have he : missing arc Finset.univ u = Finset.univ.image (fun x : Fin n => (opposite u.1,x)) := by
    ext v
    rw [mem_missing]
    change v ∈ Finset.univ ∧ CSS.gap arc u v ↔ _
    simp only [Finset.mem_univ, true_and, gap_iff, Finset.mem_image]
    constructor
    · intro h
      exact ⟨v.2,Prod.ext h.symm rfl⟩
    · rintro ⟨x,rfl⟩
      rfl
  rw [he, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h),
    Finset.card_univ, Fintype.card_fin]

theorem gamma_exact (n : ℕ) : gamma (arc (n := n)) = 2 * n ^ 2 := by
  have h := twice_gamma (arc (n := n))
  simp only [gaps,missing_card,Finset.sum_const,Finset.card_univ,Vertex,
    Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
  have h' : 4*n*n = 2*(2*n^2) := by ring
  omega

end Square

end Chc
