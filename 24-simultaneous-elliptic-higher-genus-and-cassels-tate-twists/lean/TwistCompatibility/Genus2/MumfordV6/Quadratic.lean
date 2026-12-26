import TwistCompatibility.Genus2.PadicGeneral.DivClass
import TwistCompatibility.Genus2.PadicGeneral.TreeShort

noncomputable section
namespace TwistCompatibility.Genus2.MumfordV6.Quadratic

open Polynomial PadicGeneral PadicGeneral.Mumford Elliptic.Odd
open scoped Classical

abbrev Ext {K : Type*} [Field K] (k : K) := QuadraticAlgebra K k 0

variable {K : Type*} [Field K] {k : K} {x : Ext k}

def poly (a k : K) := (X - C a)^2 - C k

theorem poly_degree (a k : K) : (poly a k).Monic ∧ (poly a k).natDegree = 2 := by
  have h : (C k).natDegree < ((X-C a)^2).natDegree := by simp
  exact ⟨((monic_X_sub_C _).pow 2).sub_of_left (degree_lt_degree h),
    (natDegree_sub_eq_left_of_natDegree_lt h).trans (by simp)⟩

theorem norm_formula (x : Ext k) : x.norm = x.re^2 - k*x.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem center_eval (x : Ext k) (a : K) :
    eval a (poly x.re (k*x.im^2)) = (x - algebraMap K _ a).norm := by
  rw [norm_formula,poly,eval_sub,eval_pow,eval_sub,eval_X,eval_C,eval_C]
  change (a-x.re)^2 - k*x.im^2 = (x.re-a)^2 - k*(x.im-0)^2
  ring

theorem eval_zero (x : Ext k) : aeval x (poly x.re (k*x.im^2)) = 0 := by
  rw [poly,map_sub,map_pow,map_sub,aeval_X,aeval_C,aeval_C,pow_two]
  apply QuadraticAlgebra.ext
  · change (x.re-x.re)*(x.re-x.re)+k*(x.im-0)*(x.im-0)-k*x.im^2 = 0
    ring
  change (x.re-x.re)*(x.im-0)+(x.im-0)*(x.re-x.re)+0*(x.im-0)*(x.im-0)-0 = 0
  ring

theorem kernel (hx : x.im ≠ 0) (g : K[X]) :
    poly x.re (k*x.im^2) ∣ g ↔ aeval x g = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [map_mul,eval_zero,zero_mul]
  intro he
  let f := poly x.re (k*x.im^2)
  obtain ⟨hm,hn⟩ := poly_degree x.re (k*x.im^2)
  change f ∣ g
  rw [← modByMonic_eq_zero_iff_dvd hm]
  have hr := congrArg (aeval x) (modByMonic_add_div g f)
  rw [map_add,map_mul,show aeval x f = 0 from eval_zero x,zero_mul,add_zero,he] at hr
  let h := g %ₘ f
  change h = 0
  by_contra ht
  have hl : h.natDegree < 2 := (natDegree_lt_natDegree ht (degree_modByMonic_lt g hm)).trans_eq hn
  have hb : h = C (h.coeff 0) + C (h.coeff 1) * X := by
    simpa [Finset.sum_range_succ] using h.as_sum_range_C_mul_X_pow' hl
  change aeval x h = 0 at hr
  have ha := (congrArg (aeval x) hb).symm.trans hr
  rw [map_add,map_mul,aeval_C,aeval_C,aeval_X] at ha
  have him := congrArg QuadraticAlgebra.im ha
  change 0 + (h.coeff 1*x.im + 0*x.re + 0*0*x.im) = 0 at him
  simp only [zero_mul,add_zero,zero_add] at him
  have hc := (mul_eq_zero.mp him).resolve_right hx
  rw [hc,map_zero (algebraMap K (Ext k)),zero_mul,add_zero] at ha
  have hr' : h.coeff 0 = 0 := congrArg QuadraticAlgebra.re ha
  exact ht (hb.trans (by rw [hc,hr',map_zero,zero_mul,zero_add]))

theorem onto (hx : x.im ≠ 0) (y : Ext k) : ∃ g : K[X], aeval x g = y := by
  refine ⟨C (y.re-y.im/x.im*x.re)+C (y.im/x.im)*X,?_⟩
  rw [map_add,map_mul,aeval_X,aeval_C,aeval_C]
  apply QuadraticAlgebra.ext
  · change y.re-y.im/x.im*x.re+(y.im/x.im*x.re+k*0*x.im) = y.re
    ring
  change 0+(y.im/x.im*x.im+0*x.re+0*0*x.im) = y.im
  simp [hx]

variable {p : ℕ} [Fact p.Prime] {r : Fin 5 → ℚ_[p]} {e t : ℚ_[p]} {z : Ext t}

/-- A point on the quadratic extension with nonrational abscissa gives a
closed quadratic divisor, and conversely. -/
theorem hit_iff (hz : z.im ≠ 0) :
    IsSquare (aeval z (polynomial r e)) ↔
      ∃ v, Reduced r e (poly z.re (t*z.im^2)) v := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨g,rfl⟩ := onto hz y
    obtain ⟨hm,hn⟩ := poly_degree z.re (t*z.im^2)
    have hg : poly z.re (t*z.im^2) ∣ g^2-polynomial r e := by
      rw [kernel hz,map_sub,map_pow,hy,pow_two,sub_self]
    exact ⟨_,hm,hn.le,degree_modByMonic_lt _ hm,replace_ordinate hg (dvd_modByMonic_sub _ _)⟩
  rintro ⟨v,_,_,_,h⟩
  rw [kernel hz,map_sub,map_pow,sub_eq_zero] at h
  rw [← h]
  exact IsSquare.sq _

theorem center (h : ¬ IsSquare k) : k ≠ 0 := fun he => h (he.symm ▸ IsSquare.zero)

theorem norm_ne (h : ¬ IsSquare k) (hx : x.im ≠ 0) : x.norm ≠ 0 := by
  rw [norm_formula,Ne,sub_eq_zero]
  intro he
  apply h
  exact (isSquare_iff_exists_sq _).mpr ⟨x.re/x.im,by rw [div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]⟩

theorem offset_ne (h : ¬ IsSquare k) (hx : x.im ≠ 0) (a : K) :
    (x-algebraMap K _ a).norm ≠ 0 := norm_ne h (show x.im-0 ≠ 0 by rwa [sub_zero])

def vector (r : Fin 5 → ℚ_[p]) (z : Ext t) : Fin 5 → Elliptic.Odd.Class :=
  fun i => cl (z-algebraMap ℚ_[p] _ (r i)).norm

theorem center_descent (he : e ≠ 0) (h : ¬ IsSquare t) (hz : z.im ≠ 0) :
    descent r e (poly z.re (t*z.im^2)) = vector r z := by
  funext i
  rw [descent,regular,center_eval,ite_eq_right (offset_ne h hz _),(poly_degree _ _).2,
    cl_mul (pow_ne_zero _ (neg_ne_zero.mpr he)) (offset_ne h hz _),
    cl_square (pow_ne_zero _ (neg_ne_zero.mpr he)) (IsSquare.sq _),zero_add]
  rfl

theorem complete_square {u v : ℚ_[p][X]} (hu : Reduced r e u v) (hs : ¬u.Splits) :
    ∃ a k : ℚ_[p], ¬ IsSquare k ∧ u = poly a k := by
  obtain ⟨hn,ha⟩ := nonsplit_quad hu hs
  let a := -(u.coeff 1)/2
  let k := a^2-u.coeff 0
  have he : u = poly a k := by
    refine (quadratic_form hu.1 hn).trans ?_
    have hz : C a * 2 = -C (u.coeff 1) := by
      rw [← map_ofNat C,← map_mul,← map_neg]
      congr 1
      unfold a
      field_simp
    unfold poly k
    rw [map_sub,map_pow]
    linear_combination X*hz
  refine ⟨a,k,?_,he⟩
  rintro ⟨w,hw⟩
  apply ha (w+a)
  rw [he,poly,eval_sub,eval_pow,eval_sub,eval_X,eval_C,eval_C,add_sub_cancel_right,hw,pow_two,sub_self]

end TwistCompatibility.Genus2.MumfordV6.Quadratic
