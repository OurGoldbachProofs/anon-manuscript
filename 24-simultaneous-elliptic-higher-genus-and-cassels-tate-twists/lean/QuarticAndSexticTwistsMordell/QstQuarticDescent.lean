module
public import QuarticAndSexticTwistsMordell.QstQuarticHom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine

variable {K : Type} [Field K]

/-- The two axes correspond to infinity and the finite two-torsion point.
The other classes are represented by nonzero abscissas. -/
def kummerLabel (b d : K) : Prop :=
  IsSquare d ∨ IsSquare (b/d) ∨
    ∃ x y : K, x ≠ 0 ∧ y^2 = x*(x^2+b) ∧ IsSquare (x/d)

theorem kummer_quartic {b d : K} (hd : d ≠ 0) :
    kummerLabel b d ↔ ∃ U V w : K, (U ≠ 0 ∨ V ≠ 0) ∧ w^2 = d^3*U^4+d*b*V^4 := by
  constructor
  · rintro (⟨a,ha⟩|⟨a,ha⟩|⟨x,y,hx,he,a,ha⟩)
    · exact ⟨1,0,d*a,.inl one_ne_zero,by rw [ha];ring⟩
    · rw [div_eq_iff hd] at ha
      exact ⟨0,1,d*a,.inr one_ne_zero,by rw [ha];ring⟩
    · rw [div_eq_iff hd] at ha
      have hu : a ≠ 0 := by intro hz; rw [hz] at ha;apply hx;simpa using ha
      refine ⟨a,1,y/a,.inr one_ne_zero,?_⟩
      rw [div_pow,he,ha]
      field_simp
  · rintro ⟨U,V,w,h,he⟩
    by_cases hv : V = 0
    · have hu := h.resolve_right (not_not.mpr hv)
      subst V
      left
      refine ⟨w/(d*U^2),?_⟩
      rw [← sq,div_pow,he]
      field_simp
      ring
    by_cases hu : U = 0
    · subst U
      right;left
      refine ⟨w/(d*V^2),?_⟩
      rw [← sq,div_pow,he]
      field_simp
      ring
    right;right
    refine ⟨d*(U/V)^2,w*U/V^3,by positivity,?_,U/V,?_⟩
    · rw [div_pow,mul_pow,he]
      field_simp
    · field_simp

variable {D E s u v : ℚ}

lemma qMapPreimage (hE : E ≠ 0) (he : E = -4*D*s^4)
    (h : (qCurve E).Nonsingular u v) (hu : u ≠ 0) (r : ℚ) (hr : u = r*r) :
    ∃ P, qMap s hE he P = Point.some u v h := by
  have hs : s ≠ 0 := by intro hh;apply hE;rw [he,hh];ring
  have hD : D ≠ 0 := by intro hh;apply hE;rw [he,hh];ring
  have hr0 : r ≠ 0 := by intro hh;rw [hh,zero_mul] at hr;exact hu hr
  let x := (u+v/r)/(2*s^2)
  have heq := qEquation h
  rw [he,hr] at heq
  have hx : x^2 - D = u*x/s^2 := by
    unfold x
    rw [hr]
    field_simp
    linear_combination heq
  have hx0 : x ≠ 0 := by intro hh;rw [hh] at hx;apply hD;simpa using hx
  have hy : (qCurve D).Nonsingular x (r*x/s) := by
    apply qSmooth hD
    rw [hx,hr]
    field_simp
  refine ⟨Point.some _ _ hy,?_⟩
  rw [qMap,dite_eq_right hx0, Point.some.injEq]
  unfold qX qY
  constructor
  · rw [hx]; field_simp
  · have ht : 2*s^2*r*x = u*r+v := by unfold x;field_simp
    field_simp
    have hh := (eq_div_iff (pow_ne_zero 2 hs)).mp hx
    linear_combination x*ht - r*hh

/-- The same criterion applies to the forward map and to its scaled dual. -/
theorem qMap_image_iff (hE : E ≠ 0) (he : E = -4*D*s^4)
    (h : (qCurve E).Nonsingular u v) :
    (∃ P, qMap s hE he P = Point.some u v h) ↔ IsSquare (if u = 0 then -E else u) := by
  have hs : s ≠ 0 := by intro hh;apply hE;rw [he,hh];ring
  have hD : D ≠ 0 := by intro hh;apply hE;rw [he,hh];ring
  constructor
  · rintro ⟨P,hp⟩
    cases P with
    | zero => exact (Point.some_ne_zero h hp.symm).elim
    | some x y hy =>
      by_cases hx : x = 0
      · rw [qMap,dite_eq_left hx] at hp
        exact (Point.some_ne_zero h hp.symm).elim
      rw [qMap,dite_eq_right hx,Point.some.injEq] at hp
      split
      next hu =>
        have h0 := hp.1.trans hu
        unfold qX at h0
        have ht := sub_eq_zero.mp ((div_eq_zero_iff.mp
          ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hs))).resolve_right hx)
        exact ⟨2*s^2*x,by rw [he,← ht];ring⟩
      next =>
        refine ⟨s*y/x,?_⟩
        rw [← hp.1,← sq,div_pow,mul_pow,qEquation hy]
        unfold qX
        field_simp
  · intro ht
    by_cases hu : u = 0
    · rw [ite_eq_left hu] at ht
      obtain ⟨r,hr⟩ := ht
      have hy := qEquation h
      rw [hu,zero_mul,sq_eq_zero_iff] at hy
      let x := r/(2*s^2)
      have hx : x^2 = D := by
        rw [he] at hr
        unfold x
        field_simp
        linear_combination -hr
      have h0 : x ≠ 0 := by intro hh;rw [hh] at hx;apply hD;simpa using hx.symm
      have hp := qSmooth (x:=x) (y:=0) hD (by rw [hx];ring)
      refine ⟨Point.some _ _ hp,?_⟩
      rw [qMap,dite_eq_right h0,Point.some.injEq]
      simp [qX,qY,hx,hu,hy]
    · rw [ite_eq_right hu] at ht
      obtain ⟨r,hr⟩ := ht
      exact qMapPreimage hE he h hu r hr

end QuarticAndSexticTwistsMordell
