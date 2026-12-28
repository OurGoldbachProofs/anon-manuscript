import GracefulTreeLabelingAndDecompositions.GtlRosaBase
import GracefulTreeLabelingAndDecompositions.GtlRotations

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V : Type} {G : SimpleGraph V} {m k : ℕ} {f : V → ℕ}

variable {I : Type} {p : I → V → ℕ}

def orbit (h : Starters G m p) (i : I × Fin (2*m+1)) (x : V) : Fin (2*m+1) :=
  ⟨turn (2*m+1) i.2 (p i.1 x),turn_lt i.2.isLt (by have := h.bound i.1 x; omega)⟩

theorem Starters.orbit_inj (h : Starters G m p) (i : I × Fin (2*m+1)) :
    Function.Injective (orbit h i) := by
  intro x y e
  have := h.bound i.1 x
  have := h.bound i.1 y
  exact h.inj i.1 (turn_cancel (M := 2*m+1) (s := i.2) (by omega) (by omega)
    (congrArg Fin.val e))

theorem Starters.short_cover (h : Starters G m p) (x y : Fin (2*m+1))
    (a : 1 ≤ unturn (2*m+1) x y) (b : unturn (2*m+1) x y ≤ m) :
    ∃ i, Uses G (orbit h) i x y := by
  obtain ⟨i,u,v,e,t⟩ := h.cover _ a b
  have hu : p i u < 2*m+1 := by have := h.bound i u; omega
  have hv : p i v < 2*m+1 := by have := h.bound i v; omega
  let s : Fin (2*m+1) := ⟨unturn (2*m+1) (p i u) x,unturn_lt hu x.isLt⟩
  have r : turn (2*m+1) s (p i u) = x := turn_unturn hu x.isLt
  refine ⟨(i,s),u,v,e,Fin.ext r,Fin.ext ?_⟩
  change turn (2*m+1) s (p i v) = y.val
  apply unturn_cancel x.isLt (turn_lt s.isLt hv) y.isLt
  have z := unturn_forward (s := s) (a := p i u) (by omega) hv
  rw [r] at z
  omega

theorem Starters.short_unique (h : Starters G m p) {x y : Fin (2*m+1)}
    (a : 1 ≤ unturn (2*m+1) x y) (b : unturn (2*m+1) x y ≤ m)
    {i j : I × Fin (2*m+1)} (e : Uses G (orbit h) i x y)
    (r : Uses G (orbit h) j x y) : i = j := by
  obtain ⟨u,v,eu,ex,ey⟩ := e
  obtain ⟨w,z,ew,rx,ry⟩ := r
  have step : ∀ (l : I × Fin (2*m+1)) (c d : V), orbit h l c = x → orbit h l d = y →
      p l.1 c + unturn (2*m+1) x y = p l.1 d := by
    intro l c d g t
    rw [← g,← t] at b ⊢
    exact rotation_of_forward (s := l.2) (h.bound l.1 c) (h.bound l.1 d) b
  obtain ⟨eq,rfl,_⟩ := h.rigid eu ew a (step i u v ex ey) (step j w z rx ry)
  refine Prod.ext eq (Fin.ext ?_)
  have e1 : turn (2*m+1) i.2 (p i.1 u) = x.val := congrArg Fin.val ex
  have e2 : turn (2*m+1) j.2 (p j.1 u) = x.val := congrArg Fin.val rx
  rw [eq] at e1
  have hu : p j.1 u < 2*m+1 := by have := h.bound j.1 u; omega
  rw [← unturn_turn hu i.2.isLt,← unturn_turn hu j.2.isLt,e1,e2]

end GracefulTreeLabelingAndDecompositions
