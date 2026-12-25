import Poisson.Wall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Poisson.Bounds

theorem monoWeight (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y) :
    let d := fun z : ℝ => 1+12*z+78*z^2-147*z^3+56*z^4
    x^2*d y ≤ y^2*d x := by
  dsimp
  have xy : 0 ≤ x*y := mul_nonneg hx (hx.trans h)
  have e : 0 ≤ 147-56*(x+y) := by linarith
  have g : 0 ≤ x+y+12*x*y+x^2*y^2*(147-56*(x+y)) :=
    add_nonneg (by nlinarith only [hx,h,xy]) (mul_nonneg (by positivity) e)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) g]

theorem polynomials (z : ℝ) :
    1+12*z+78*z^2-147*z^3+56*z^4 =
        (1-z)*(1+13*z+91*z^2-56*z^3) ∧
    1+12*(1-z)+78*(1-z)^2-147*(1-z)^3+56*(1-z)^4 =
        49*z-27*z^2-77*z^3+56*z^4 ∧
    0 < 100000-281676*z+253477*z^2 ∧
    0 < 400000-3*281676*z+2*253477*z^2 := by
  refine ⟨by ring, by ring, ?_, ?_⟩
  · nlinarith only [sq_nonneg (2*253477*z-281676)]
  · nlinarith only [sq_nonneg (4*253477*z-3*281676)]

theorem envelope (U V k l c z : ℝ) :
    (V^2*l+U^2*k-2*U*V*c)*(k+c*z)*(l*z+c) -
     (k*l-c^2)*(V^2*(l*z+c)+U^2*z*(k+c*z)) =
     c*(V*(l*z+c)-U*(k+c*z))^2 := by ring

theorem capped (U V k l z : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V) (hk : 0 < k)
    (hz : 0 < z) (hl : 1/4 < k*l) (h : 2*k*U ≤ V) :
    V^2/(k+z/2) + U^2*z/(l*z+1/2) ≤ V^2/k := by
  have h1 : 0 < l := pos_of_mul_pos_right (by linarith : 0 < k*l) hk.le
  field_simp
  have A : 4*k^2*U^2 ≤ V^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ V+2*k*U by positivity)]
  have B : k*U^2 ≤ l*V^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left A h1.le,
      mul_nonneg (show 0 ≤ 4*k*l-1 by linarith) (show 0 ≤ k*U^2 by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left A hz.le,mul_le_mul_of_nonneg_left B (sq_nonneg z)]

theorem tangent (s b d k : ℝ) (hd : 0 ≤ d) (hk : 0 ≤ k) :
    d*(1-b)^2-k*b*(1-b)+(b-s)*(2*d*(1-b)+k*(1-2*b)) ≤
    d*(1-s)^2-k*s*(1-s) := by
  nlinarith only [mul_nonneg (add_nonneg hd hk) (sq_nonneg (b-s))]

theorem secant (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1/((1-t)*x+t*y) ≤ (1-t)/x+t/y := by
  have h : 0 < (1-t)*x+t*y := by
    rcases ht.eq_or_lt with he|he
    · rw [← he]; simp [hx]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hx.le) (by positivity)
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (x-y))]

theorem cross (A B u v : ℝ) (hA : 0 < A) (hB : B^2 ≤ A*v) :
    2*B*u ≤ A*u^2 + v := by
  apply le_of_mul_le_mul_left _ hA
  nlinarith only [sq_nonneg (A*u-B),hB]

#print axioms monoWeight
#print axioms polynomials
#print axioms envelope
#print axioms capped
#print axioms tangent
#print axioms secant
#print axioms cross
end Poisson.Bounds
