import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace WeylRank

-- Coordinates are x₁,...,x₅,√3 w. Reflect and multiply by four.
def reflect (x y z u v w : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :=
  let t := x+y+z+u+v+3*w
  F (4*x-t) (4*y-t) (4*z-t) (4*u-t) (4*v-t) (4*w-t)

def form2 (p0 p1 x y z u v w : ℝ) :=
  let a := x^2+y^2+z^2+u^2+v^2
  p0*w^2 + p1*a

theorem rank2 (p0 p1 : ℝ)
    (h : ∀ x y z u v w, 16*form2 p0 p1 x y z u v w =
      reflect x y z u v w (form2 p0 p1))
    (e0 : p0 = 0) :
    p1 = 0 := by
  have c0 := h 0 0 0 0 0 1
  norm_num [reflect,form2] at c0
  linarith

def form4 (p0 p1 p2 p3 x y z u v w : ℝ) :=
  let a := x^2+y^2+z^2+u^2+v^2
  let b := x^4+y^4+z^4+u^4+v^4
  p0*w^4 + p1*w^2*a + p2*a^2 + p3*b

theorem rank4 (p0 p1 p2 p3 : ℝ)
    (h : ∀ x y z u v w, 256*form4 p0 p1 p2 p3 x y z u v w =
      reflect x y z u v w (form4 p0 p1 p2 p3))
    (e0 : p0 = 0) :
    p1 = 0 ∧ p2 = 0 ∧ p3 = 0 := by
  have c0 := h 0 0 0 0 0 1
  have c1 := h 0 0 0 0 1 0
  have c2 := h 0 0 0 0 1 1
  norm_num [reflect,form4] at c0 c1 c2
  refine ⟨?_ ,?_ ,?_ ⟩ <;> linarith

def form6 (p0 p1 p2 p3 p4 p5 p6 p7 x y z u v w : ℝ) :=
  let a := x^2+y^2+z^2+u^2+v^2
  let b := x^4+y^4+z^4+u^4+v^4
  let c := x^6+y^6+z^6+u^6+v^6
  p0*w^6 + p1*w^4*a + p2*w^2*a^2 + p3*w^2*b + p4*a^3 + p5*a*b + p6*c + p7*w*x*y*z*u*v

theorem rank6 (p0 p1 p2 p3 p4 p5 p6 p7 : ℝ)
    (h : ∀ x y z u v w, 4096*form6 p0 p1 p2 p3 p4 p5 p6 p7 x y z u v w =
      reflect x y z u v w (form6 p0 p1 p2 p3 p4 p5 p6 p7))
    (e0 : p0 = 0) (e1 : p1 = 0) :
    p2 = 0 ∧ p3 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0 := by
  have c0 := h 0 0 0 0 0 1
  have c1 := h 0 0 0 0 1 0
  have c2 := h 0 0 0 0 1 1
  have c3 := h 0 0 0 0 1 2
  have c4 := h 0 0 0 0 2 1
  have c5 := h 0 0 0 1 1 0
  norm_num [reflect,form6] at c0 c1 c2 c3 c4 c5
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> linarith

theorem alpha (a m t u h : ℝ) (ht : 0 < t) (he : t ≤ 7353/1000)
    (ha : a*t = u-6*m+h)
    (hu : 2000*u > 9000*m+4*7353) (hv : 5000*u+2*7353 < 35000*m)
    (hl : -3/2*(t-m) ≤ h) (hh : h ≤ t-m) :
    1/2 ≤ a ∧ a ≤ 3/5 := by
  constructor
  · apply le_of_mul_le_mul_right _ ht
    linarith
  · apply le_of_mul_le_mul_right _ ht
    linarith
end WeylRank

#print axioms WeylRank.rank2
#print axioms WeylRank.rank4
#print axioms WeylRank.rank6
#print axioms WeylRank.alpha
