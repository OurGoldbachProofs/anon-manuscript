import GracefulTreeLabelingAndDecompositions.GtlWedge
import GracefulTreeLabelingAndDecompositions.GtlInflation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {m n : ℕ} {f : V → ℕ} {g : W → ℕ} {c : W → Fin 2}
variable {k l : ℕ} {a : V} {b : W}

def joinLabel (b : W) (f : V → ℕ) (g : W → ℕ) (k n : ℕ) : Joint V W b → ℕ
  | Sum.inl x => inflate k n (f x)
  | Sum.inr y => k+g y.val

theorem join_right [DecidableEq W] (r : f a = k) (z : g b = 0) (y : W) :
    joinLabel b f g k n (rightLeg a b y) = k+g y := by
  by_cases e : y = b
  · subst y
    simp [rightLeg,joinLabel,inflate,r,z]
  · simp [rightLeg,joinLabel,e]

theorem join_bound (h : IsAlpha G m k f) (s : IsGraceful H n g) (x : Joint V W b) :
    joinLabel b f g k n x ≤ m+n := by
  rcases x with x|y
  · have := h.bound x
    simp only [joinLabel,inflate]
    split <;> omega
  · have := h.cut
    have := s.bound y.val
    simp only [joinLabel]
    omega

theorem join_inj (h : IsAlpha G m k f) (s : IsGraceful H n g) (z : g b = 0) :
    Function.Injective (joinLabel b f g k n) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (h.inj (inflate_inj k n e))
  · have w := (inflate_collision (a := f x) (k := k) (s.bound y.val) e).2
    exact (y.property (s.inj (w.trans z.symm))).elim
  · have w := (inflate_collision (a := f y) (k := k) (s.bound x.val) e.symm).2
    exact (x.property (s.inj (w.trans z.symm))).elim
  · exact congrArg Sum.inr (Subtype.ext (s.inj (Nat.add_left_cancel (show k+g x.val = k+g y.val from e))))

end GracefulTreeLabelingAndDecompositions
