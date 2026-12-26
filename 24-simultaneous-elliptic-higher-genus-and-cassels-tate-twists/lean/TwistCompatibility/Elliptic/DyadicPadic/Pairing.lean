import TwistCompatibility.Elliptic.DyadicPadic.Steinberg
import TwistCompatibility.Elliptic.DyadicPadic.Secant
import TwistCompatibility.Elliptic.Private

noncomputable section
namespace TwistCompatibility.Elliptic.DyadicPadic
open TwistCompatibility.Elliptic.Odd (Distinct Point)
local notation "F" => ZMod 2

def pack (a b : Cl2) := code a + 8*code b

def cross (a b f g : Cl2) : F := hilbert2 a g + hilbert2 b f

theorem pack_add (a b f g : Cl2) : pack (a+f) (b+g) = pack a b ^^^ pack f g := by
  revert a b f g
  decide +kernel

theorem pack_inj (a b f g : Cl2) (h : pack a b = pack f g) : a = f ∧ b = g := by
  revert a b f g
  decide +kernel

theorem pack_lt (a b : Cl2) : pack a b < 64 := by
  revert a b
  decide +kernel

def split (a b : Cl2) : Restoration.Local :=
  (![a.1,b.1],![a.2.1+a.2.2,b.2.1+b.2.2])

theorem restoration (a b f g : Cl2) :
    cross a b f g = Restoration.hilbert 0 (split a b) (split f g) +
      Upstream.Graph.pair ![a.2.1,b.2.1] ![f.2.1,g.2.1] := by
  simp [cross,hilbert2,Restoration.hilbert,split,Upstream.Graph.pair]
  ring

theorem boundary_form (a b f g : Cl2) :
    cross a b f g = Boundary.form (Boundary.vec (pack a b)) (Boundary.vec (pack f g)) := by
  have he : ∀ u v : Cl2,
      Boundary.vec (pack u v) = ![u.2.1,u.2.2,u.1,v.2.1,v.2.2,v.1,0,0] := by
    intro u v
    funext i
    revert u v i
    decide +kernel
  rw [he,he]
  simp [cross,hilbert2,Boundary.form]
  ring

variable {h k : ℚ_[2]} {a b c f g j : Cl2}

theorem shifted_zero (s : Distinct h k) (m : Hit h k a b c) :
    hilbert2 (a+cl2 h) (b+cl2 (-h)) = 0 := by
  rcases m with ⟨rfl,rfl,rfl⟩|⟨x,m⟩
  · rw [zero_add,zero_add,cl_neg s.left]
    exact (by decide +kernel : ∀ a : Cl2, hilbert2 a ((0,1,1)+a) = 0) _
  by_cases hx : x = 0
  · subst x
    rw [m.2.2.1 s.left.symm,zero_sub,twice]
    simp [hilbert2]
  by_cases ht : x = h
  · subst x
    rw [m.2.1 s.left,twice]
    simp [hilbert2]
  have hz := steinberg (div_ne_zero hx s.left) (mt (div_eq_one_iff_eq s.left).mp ht)
  rw [show 1-x/h = (x-h)/(-h) by field_simp [s.left]; ring, cl_div hx s.left,
    cl_div (sub_ne_zero.mpr ht) (neg_ne_zero.mpr s.left)] at hz
  rw [m.2.1 hx,m.2.2.1 ht]
  exact hz

theorem polarization (a b f g u v : Cl2) :
    cross a b f g =
      hilbert2 (a+f+u) (b+g+v) + hilbert2 (a+u) (b+v) + hilbert2 (f+u) (g+v) + hilbert2 u v := by
  simp [cross,hilbert2]
  grind

theorem orthogonal (s : Distinct h k) (m : Hit h k a b c) (n : Hit h k f g j) :
    cross a b f g = 0 := by
  have hz := shifted_zero s (zero_hit h k)
  rw [zero_add,zero_add] at hz
  rw [polarization _ _ _ _ (cl2 h) (cl2 (-h)),shifted_zero s (add_hit s m n),
    shifted_zero s m,shifted_zero s n,hz,zero_add,zero_add,zero_add]

theorem kummer_pair (s : Distinct h k) (P Q : Point h k) :
    cross (kummerMap2 h k P).1 (kummerMap2 h k P).2.1
      (kummerMap2 h k Q).1 (kummerMap2 h k Q).2.1 = 0 :=
  orthogonal s (c := (kummerMap2 h k P).2.2) (j := (kummerMap2 h k Q).2.2)
    ((range_iff s).mp ⟨P,rfl⟩) ((range_iff s).mp ⟨Q,rfl⟩)

end TwistCompatibility.Elliptic.DyadicPadic
