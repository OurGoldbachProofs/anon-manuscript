import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.BooleanSlice
abbrev F := ZMod 2
variable {V : Type} [AddCommGroup V]

/-- The polarization at the origin. -/
def pol (f : V → F) (u v : V) := f 0 + f u + f v + f (u+v)

/-- Vanishing third differences, including translated cubes. -/
def Quad (f : V → F) :=
  ∀ x u v : V, f x + f (x+u) + f (x+v) + f (x+u+v) = pol f u v

theorem missing_corner (f : V → F) (hf : Quad f) (x u v w : V)
    (h0 : f x = 0) (h1 : f (x+u) = 0) (h2 : f (x+v) = 0)
    (h3 : f (x+u+v) = 0) (h4 : f (x+w) = 0)
    (h5 : f (x+w+u) = 0) (h6 : f (x+w+v) = 0) : f (x+w+u+v) = 0 := by
  have e := (hf (x+w) u v).trans (hf x u v).symm
  simpa [h0,h1,h2,h3,h4,h5,h6] using e

/-- Gluing two slices along the chosen bit. -/
def glue (f g : V → F) (p : F × V) : F := f p.2 + p.1 * (g p.2 - f p.2)

omit [AddCommGroup V] in
lemma pieces (f g : V → F) (x : V) :
    glue f g (0,x) = f x ∧ glue f g (1,x) = g x := by
  simp [glue]

lemma necessary (f g : V → F) (h : Quad (glue f g)) (u v : V) :
    pol f u v = pol g u v := by
  have e := (h (0,0) (0,u) (0,v)).trans (h (1,0) (0,u) (0,v)).symm
  simpa [pol,glue] using e

lemma affine_difference (f g : V → F)
    (h : ∀ u v, pol f u v = pol g u v) (x u : V) :
    g (x+u)-f (x+u) = (g x-f x)+(g u-f u)-(g 0-f 0) := by
  have e := h x u
  unfold pol at e
  generalize f (x+u) = a, f 0 = b, f x = c, f u = d, g (x+u) = i, g 0 = j, g x = k, g u = l at *
  revert e
  exact (by decide : ∀ a b c d i j k l : F, b+c+d+a=j+k+l+i → i-a=(k-c)+(l-d)-(j-b)) a b c d i j k l

theorem glue_iff (f g : V → F) (hf : Quad f) :
    Quad (glue f g) ↔ ∀ u v, pol f u v = pol g u v := by
  refine ⟨necessary _ _,fun h => ?_⟩
  rintro ⟨t,x⟩ ⟨a,u⟩ ⟨b,v⟩
  change glue f g (t,x) + glue f g (t+a,x+u) + glue f g (t+b,x+v) +
    glue f g (t+a+b,x+u+v) =
    glue f g (0,0) + glue f g (a,u) + glue f g (b,v) + glue f g (a+b,u+v)
  simp only [glue,affine_difference f g h]
  have e := hf x u v
  unfold pol at e
  linear_combination (norm := ring_nf) e
  simp [show (4:F) = 0 by decide,show (2:F) = 0 by decide]

end SelmerDescent.BooleanSlice
