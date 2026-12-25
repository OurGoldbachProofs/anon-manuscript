import TwistCompatibility.Elliptic.Mixed.OddImage
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace TwistCompatibility.Elliptic.Mixed.Isogeny

open QuadraticAlgebra

variable {k : Type} [Field k] [CharZero k]

/-- Coordinates for the dual 2-isogeny. -/
def abscissa (a e X : k) := (X^2 - 2*a*X + e)/(4*X)
def ordinate (e X Y : k) := Y*(X^2-e)/(8*X^2)

theorem quotient_point {a b e X Y : k} (he : e = a^2-4*b)
    (hn : X ≠ 0) (hY : Y^2 = X * (X^2 - 2*a*X + e)) :
    let x := abscissa a e X
    (ordinate e X Y)^2 = x * (x^2 + a*x + b) := by
  have h : (abscissa a e X)^2 + a*(abscissa a e X) + b = ((X^2-e)/(4*X))^2 := by
    unfold abscissa
    field_simp
    rw [he]
    ring
  dsimp only
  rw [h]
  unfold ordinate abscissa
  rw [div_pow,mul_pow,hY]
  field_simp
  ring

abbrev Ext (D : k) := QuadraticAlgebra k D 0

/-- x minus the nonrational root d(-A+√D)/2. -/
def κ (A D d x : k) : Ext D := ⟨x + A*d/2,-d/2⟩

theorem kernel_identity (A D d X : k) (hn : X ≠ 0) :
    κ A D d (abscissa (A*d) (D*d^2) X) * QuadraticAlgebra.C X =
      (⟨X/2,-d/2⟩ : Ext D)^2 := by
  ext <;> simp only [κ,sq,re_mul,im_mul,re_C,im_C,abscissa] <;>
    field_simp <;> ring

/-- Rational classes in the image of the ordinary Kummer map, with
infinity and affine points handled separately. -/
def kummer (A D d u : k) : Prop :=
  IsSquare (QuadraticAlgebra.C u : Ext D) ∨ ∃ x y : k,
    y^2 = x * (x^2 + A*d*x + d^2) ∧ IsSquare (κ A D d x * QuadraticAlgebra.C u)

theorem kernel_embedding (A D d u : k) (he : D = A^2-4)
    (hu : inImage (2*(A*d)) (D*d^2) u) : kummer A D d u := by
  rcases hu with h|⟨X,Y,hn,hY,h⟩
  · exact Or.inl (h.map (algebraMap k (Ext D)))
  have he' : D*d^2 = (A*d)^2 - 4*d^2 := by rw [he]; ring
  refine Or.inr ⟨_,_,quotient_point he' hn hY,?_⟩
  have ht : IsSquare (X * u * X⁻¹^2) := h.mul ⟨_,sq _⟩
  have h' := ht.map (algebraMap k (Ext D))
  have hκ := (isSquare_iff_exists_sq _).mpr
    ⟨_,kernel_identity A D d X hn⟩
  have hb := hκ.mul h'
  rw [mul_assoc,← algebraMap_eq,← map_mul] at hb
  rw [show X * (X * u * X⁻¹^2) = u by field_simp] at hb
  exact hb

omit [CharZero k] in
/-- The class D is trivial in the quadratic algebra. Thus a product and
its complementary product impose identical conditions. -/
theorem by_complement (A D d u v : k) (huv : u*v = D) (hv : v ≠ 0)
    (h : kummer A D d v) : kummer A D d u := by
  have ht : IsSquare (QuadraticAlgebra.C (u*v) : Ext D) := by
    rw [huv]
    exact ⟨⟨0,1⟩,by ext <;> simp⟩
  have hs := ht.mul (show IsSquare (QuadraticAlgebra.C (v⁻¹^2) : Ext D) from
    (show IsSquare (v⁻¹^2) from ⟨_,sq _⟩).map (algebraMap k (Ext D)))
  rw [← QuadraticAlgebra.C_mul] at hs
  have eq : (QuadraticAlgebra.C v : Ext D) * QuadraticAlgebra.C (u*v*v⁻¹^2) =
      QuadraticAlgebra.C u := by
    rw [← QuadraticAlgebra.C_mul,show v * (u*v*v⁻¹^2) = u by field_simp]
  rcases h with h|⟨x,y,hx,h⟩
  · exact Or.inl (eq ▸ h.mul hs)
  have he := h.mul hs
  rw [mul_assoc,eq] at he
  exact Or.inr ⟨x,y,hx,he⟩

end TwistCompatibility.Elliptic.Mixed.Isogeny
