import FixedResidueHughes.ShiftFrontier

namespace FixedResidueHughes

/-- The Bezout coefficients are chosen once for all values of h. -/
theorem affineDet {R : Type} [CommRing R] (a b f g h B : R)
    (hd : a*g-b*f=1) :
    a*(g*h+B)-b*(f*h+B)=h+B*(a-b) := by
  linear_combination h*hd

theorem shearRemoval {K : Type} [Field K] (a b f g h t z : K)
    (ha : a ≠ 0) (hd : a*g-b*f=1) :
    b*z+g*h*t=b*(z+f*h*t/a)+h*t/a := by
  field_simp
  linear_combination h*t*hd

theorem shearVolume {K : Type} [Field K] (a b f g h u v : K)
    (ha : a ≠ 0) (hd : a*g-b*f=1) :
    (f*h*u+g*h*v) - f*h/a*(a*u+b*v) = h*v/a := by
  field_simp
  linear_combination h*v*hd

/-- The dual variables on the two lines have a common value when
the parameter H vanishes. Their slope difference is a unit. -/
theorem dualSlopes {K : Type} [Field K] (a b f g h B u v : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : a*g-b*f=1) :
    let H := h+B*(a-b)
    let X := v-(f*h+B)*u/a
    let Y := v-(g*h+B)*u/b
    X-Y=H*u/(a*b) ∧
    ((g*h+B)*u-b*v)*(a*v-(f*h+B)*u) = -a*b*X*Y := by
  dsimp only
  constructor
  · field_simp
    linear_combination u*h*hd
  · field_simp
    ring

theorem dualCoordinates {R : Type} [CommRing R] (x y D h : R) (he : x-y=D*h) :
    y=x-D*h := by linear_combination -he

theorem independentSlopes {K : Type} [Field K] (d e u a b : K)
    (hd : d ≠ e) (ha : u+d*a=0) (hb : u+e*a=0)
    (h : b=u) : a=0 ∧ b=0 := by
  have hv : (d-e)*a=0 := by linear_combination ha-hb
  have hz := (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hd)
  subst a
  simp only [mul_zero,add_zero] at ha
  exact ⟨rfl,h.trans ha⟩

theorem interceptAtPole {R : Type} [CommRing R] (t a b c : R) :
    (a*t+c)*(b*t+c)=a*b*t^2+(a+b)*c*t+c^2 := by ring

theorem poleSurvives {K : Type} [Field K] (a b c : K) (hc : c ≠ 0) :
    (a*0+c)*(b*0+c) ≠ 0 := by simpa using mul_ne_zero hc hc

theorem translatedIntercept {R : Type} [CommRing R] (a h u c v : R) :
    a*(h+u)+(c+v-a*u)=a*h+c+v := by ring

/-- At most one intercept causes a collision between distinct slopes. -/
theorem collisionUnique {K : Type} [Field K] (a b r s x y : K)
    (hab : a ≠ b) (hx : a*x+r=b*x+s) (hy : a*y+r=b*y+s) :
    x=y := by
  have h : (a-b)*(x-y)=0 := by linear_combination hx-hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab))

theorem sameLine {R : Type} [CommRing R] (a b x y t : R) :
    a*(y+b*t)-b*(x+a*t)=a*y-b*x := by ring

theorem shearDet {R : Type} [CommRing R] (a b x y u : R) :
    a*(y-u*x)-(b-u*a)*x=a*y-b*x := by ring

theorem slopeNonzero {K : Type} [Field K] (x y a b : K)
    (ha : x ≠ 0 ∨ y ≠ 0) (hd : a ≠ b) :
    y+a*x ≠ 0 ∨ y+b*x ≠ 0 := by
  by_contra! h
  exact ha.elim (fun e => e (independentSlopes a b y x y hd h.1 h.2 rfl).1)
    (fun e => e (independentSlopes a b y x y hd h.1 h.2 rfl).2)

theorem parallelDisplacement (A B D L t p : ℚ)
    (ha : A+B=2*t) (hb : p ≤ t+2*D) (hc : 8*D < t) (hn : 0 ≤ D)
    (hd : L=A+B-p) : 4*D < L ∧ t-2*D ≤ L := by constructor <;> linarith

theorem latticeError (a b d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 1 ≤ d) :
    a*b + d*(a+b) ≤ d*(1+a)*(1+b) := by
  nlinarith only [hd,mul_le_mul_of_nonneg_right hd (mul_nonneg ha hb)]

end FixedResidueHughes
