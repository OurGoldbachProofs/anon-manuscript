import QuadraticFormsAndSpinorGenera.SpinorHensel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Ternary

variable {p : ℕ} [Fact p.Prime]

/-- Norms from the quadratic algebra obtained by adjoining a root of -1. -/
def NormI {F : Type*} [Field F] (t : F) : Prop :=
  t ≠ 0 ∧ ∃ a b : F, t = a^2 + b^2

/-- The reduced norm of a quaternion transporting the first unit vector
into the companion lattice. The three equations are the first column
of its conjugation action in the basis e₁, e₂, 4e₃. -/
def Relative (t : ℚ_[p]) : Prop :=
  t ≠ 0 ∧ ∃ a b c d : ℚ_[p], t = a^2+b^2+c^2+d^2 ∧
    ∃ x y z : ℤ_[p],
      t*x = a^2+b^2-c^2-d^2 ∧ t*y = 2*(b*c+a*d) ∧ 4*t*z = 2*(b*d-a*c)

/-- Integral rotations in quaternion coordinates. The last two columns
are required to be integral as well. The determinant is one. -/
def Rotation (t : ℚ_[p]) : Prop :=
  t ≠ 0 ∧ ∃ a b c d : ℚ_[p], t = a^2+b^2+c^2+d^2 ∧
    ∃ x y z u v w l m n : ℤ_[p],
      t*x = a^2+b^2-c^2-d^2 ∧ t*y = 2*(b*c+a*d) ∧ 4*t*z = 2*(b*d-a*c) ∧
      t*u = 2*(b*c-a*d) ∧ t*v = a^2-b^2+c^2-d^2 ∧ 4*t*w = 2*(c*d+a*b) ∧
      t*l = 8*(b*d+a*c) ∧ t*m = 8*(c*d-a*b) ∧ t*n = a^2-b^2-c^2+d^2

theorem rotation_relative {t : ℚ_[p]} (h : Rotation t) : Relative t := by
  obtain ⟨ht,a,b,c,d,he,x,y,z,_,_,_,_,_,_,hx,hy,hz,_⟩ := h
  exact ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz⟩

theorem unit_vector {t a b c d : ℚ_[p]} {x y z : ℤ_[p]} (ht : t ≠ 0)
    (he : t = a^2+b^2+c^2+d^2) (hx : t*x = a^2+b^2-c^2-d^2)
    (hy : t*y = 2*(b*c+a*d)) (hz : 4*t*z = 2*(b*d-a*c)) : K x y z = 1 := by
  apply PadicInt.ext
  unfold K
  push_cast
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  rw [show ((16 : ℤ_[p]) : ℚ_[p]) = 16 by simpa using PadicInt.coe_natCast (p := p) 16]
  linear_combination (t*x + (a^2+b^2-c^2-d^2))*hx +
    (t*y + 2*(b*c+a*d))*hy + (4*t*z + 2*(b*d-a*c))*hz -
    (t + (a^2+b^2+c^2+d^2))*he

theorem norm_cancel {F : Type*} [Field F] {t w : F} (ht : t ≠ 0) (hw : w ≠ 0)
    (h : ∃ a b : F, a^2+b^2=w) (c d : F) (he : t*w = 2*(c^2+d^2)) :
    NormI t := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨ht, (a*(c+d)+b*(c-d))/(a^2+b^2), (a*(c-d)-b*(c+d))/(a^2+b^2), ?_⟩
  field_simp
  linear_combination (a^2+b^2)*he

theorem branch {x y z : ℤ_[p]} (h : K x y z = 1) :
    ((1-x ≠ 0) ∧ ∃ a b : ℤ_[p], a^2+b^2=1-x) ∨
    ((1+x ≠ 0) ∧ ∃ a b : ℤ_[p], a^2+b^2=1+x) := by
  by_cases hp : p = 2
  · subst p
    exact (dyadic_choice h).imp (fun hc ↦ ⟨dyadic_nonzero hc, dyadic_sum hc⟩)
      (fun hc ↦ ⟨dyadic_nonzero hc, dyadic_sum hc⟩)
  · have hu : IsUnit ((1-x)+(1+x)) := by
      rw [show (1-x)+(1+x)=2 by ring]
      exact two_unit hp
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).imp
      (fun hc ↦ ⟨hc.ne_zero, odd_unit_sum hp hc⟩) (fun hc ↦ ⟨hc.ne_zero, odd_unit_sum hp hc⟩)

theorem relative_iff (t : ℚ_[p]) : Relative t ↔ NormI t := by
  constructor
  · rintro ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz⟩
    rcases branch (unit_vector ht he hx hy hz) with ⟨hw,s,r,hr⟩|⟨hw,s,r,hr⟩
    · refine norm_cancel ht (PadicInt.coe_ne_zero.mpr hw) ⟨s,r,by rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add, hr]⟩ c d ?_
      push_cast
      linear_combination he - hx
    · refine norm_cancel ht (PadicInt.coe_ne_zero.mpr hw) ⟨s,r,by rw [← PadicInt.coe_pow, ← PadicInt.coe_pow, ← PadicInt.coe_add, hr]⟩ a b ?_
      push_cast
      linear_combination he + hx
  · rintro ⟨ht,a,b,he⟩
    exact ⟨ht,a,b,0,0,by simp [he],1,0,0,by simp [he]⟩

/-- Rotations in the first coordinate plane, in the companion basis. -/
theorem planar {a b t : ℚ_[p]} (ht : t ≠ 0) (he : t = a^2+b^2)
    (x y : ℤ_[p]) (hx : t*x = a^2-b^2) (hy : t*y = 2*(a*b)) :
    Rotation t := by
  refine ⟨ht,a,0,0,b,by simp [he],x,y,0,-y,x,0,0,0,1,?_⟩
  simp [hx, hy, ← he]

theorem unit_square_rotation {u : ℤ_[p]} (hu : IsUnit u)
    (h : ∃ a b : ℤ_[p], a^2+b^2 = u) {s : ℚ_[p]} (hs : s ≠ 0) :
    Rotation ((u : ℚ_[p])*s^2) := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  refine planar (a := (a:ℚ_[p])*s) (b := (b:ℚ_[p])*s) (mul_ne_zero (PadicInt.coe_ne_zero.mpr hu.ne_zero)
    (pow_ne_zero 2 hs)) ?_ (r*(a^2-b^2)) (r*(2*(a*b))) ?_ ?_
  · rw [← he]; push_cast; ring
  · have hr' : (u : ℚ_[p])*r = 1 := by rw [← PadicInt.coe_mul, hr, PadicInt.coe_one]
    push_cast
    linear_combination s^2*((a:ℚ_[p])^2-b^2)*hr'
  · have hr' : (u : ℚ_[p])*r = 1 := by rw [← PadicInt.coe_mul, hr, PadicInt.coe_one]
    push_cast
    rw [show ((2 : ℤ_[p]) : ℚ_[p]) = 2 by simpa using PadicInt.coe_natCast (p := p) 2]
    linear_combination 2*s^2*(a:ℚ_[p])*b*hr'

end Ternary
end QuadraticFormsAndSpinorGenera
