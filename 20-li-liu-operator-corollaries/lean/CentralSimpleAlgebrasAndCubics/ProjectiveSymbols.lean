import CentralSimpleAlgebrasAndCubics.FamilyGood

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cubic
open Cyclic

variable {K : Type*} [Field K] {a b c r s : K}

lemma scale_symbol (hr : IsPrimitiveRoot r 3) (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) :
    Nonempty (Symbol a (s^3*b) r ≃ₐ[K] Symbol a b r) := by
  have e : s^3*b*b⁻¹=s^3+a*0^3+a^2*0^3-3*a*s*0*0 := by
    simp [mul_inv_cancel_right₀ hb]
  have h := transition ha (mul_ne_zero (pow_ne_zero _ hs) hb) (inv_ne_zero hb) hr e
  rw [inv_inv] at h
  exact h

/-- An open chart works whenever its coefficient is nonzero. When both vanish,
the radicand must split in the residue field. The last condition compares
arbitrary changes of projective representative on the two open charts. -/
def Cover (a r f g : K) : Prop :=
  ((∃ c : K, c^3=a) ∨ f ≠ 0 ∨ g ≠ 0) ∧
    (f ≠ 0 → g ≠ 0 → ∀ s t : K, s ≠ 0 → t ≠ 0 →
      Nonempty (Symbol a (s^3*f) r ≃ₐ[K] Symbol a (t^3*g)⁻¹ r))

lemma cover_of_norm {u v z : K} (ha : a ≠ 0) (hr : IsPrimitiveRoot r 3)
    (h : (¬∃ d : K, d^3=a) → b ≠ 0 ∨ c ≠ 0)
    (e : b*c=u^3+a*v^3+a^2*z^3-3*a*u*v*z) : Cover a r b c := by
  refine ⟨or_iff_not_imp_left.mpr h,fun hb hc s t hs ht => ?_⟩
  obtain ⟨i⟩ := transition ha hb hc hr e
  obtain ⟨j⟩ := scale_symbol hr ha hb hs
  obtain ⟨k⟩ := scale_symbol hr ha (inv_ne_zero hc) (inv_ne_zero ht)
  rw [mul_inv,← inv_pow]
  exact ⟨(j.trans i).trans k.symm⟩

theorem family_cover {M D u x y z t : K} (hr : IsPrimitiveRoot r 3) (h3 : (3:K) ≠ 0)
    (hm : M ≠ 0) (hu : u ≠ 0) (hd : D ≠ 0) (hv : (2*M)^3=M^2*u*D)
    (he : x^3 + M^2*y^3 + D*z^3 + u*t^3 = 0)
    (hn : ¬(x=0 ∧ y=0 ∧ z=0 ∧ t=0)) :
    Cover D r (firstChart r M u y z t) (secondChart r M u y z t) := by
  obtain ⟨i,j,l,e⟩ := norm_inverse hd hv (norm_charts (cyclotomic_eq hr) he hv)
  exact cover_of_norm hd hr (fun nc => regular_charts hr h3 he hv nc hm hu hn) e

lemma family_scaling (r M u y z t s : K) :
    firstChart r M u (s*y) (s*z) (s*t) = s^3*firstChart r M u y z t ∧
    secondChart r M u (s*y) (s*z) (s*t) = (s^2)^3*secondChart r M u y z t := by
  simp only [firstChart,secondChart]
  constructor <;> ring

variable [CharZero K]

theorem cassels_cover {x y z t : K} (hr : IsPrimitiveRoot r 3)
    (he : 5*x^3+9*y^3+10*z^3+12*t^3=0) (hn : ¬(x=0 ∧ y=0 ∧ z=0 ∧ t=0)) :
    Cover 18 r (-9*planeH r x (r^2*y) (r*z))
      (-12*planeH (-(1+r)) x (r^2*y) (r*z)) := by
  have h : 5*x^3+9*(r^2*y)^3+10*(r*z)^3+12*t^3=0 := by
    rw [mul_pow,mul_pow,← pow_mul,show 2*3=3*2 by decide,pow_mul,hr.pow_eq_one,
      one_pow,one_mul,one_mul]
    exact he
  have np : ¬(x=0 ∧ r^2*y=0 ∧ r*z=0 ∧ t=0) := by simpa [hr.ne_zero (by decide)] using hn
  apply cover_of_norm (by norm_num) hr (u := 6*planeA x (r^2*y) (r*z))
    (v := 6*((x-3*(r^2*y))*t)) (z := 0)
  · intro hc
    have : NeZero (5:K) := ⟨by norm_num⟩
    have hg := chart_regular (cyclotomic_eq hr) h np hc
    by_cases hf : planeH r x (r^2*y) (r*z)=0
    · exact .inr (mul_ne_zero (by norm_num) (hg hf))
    exact .inl (mul_ne_zero (by norm_num) hf)
  linear_combination 108 * plane_identity _ _ _ _ _ (cyclotomic_eq hr) h

omit [CharZero K] in
theorem cassels_scaling (r x y z s : K) :
    planeH r (s*x) (s*y) (s*z)=s^3*planeH r x y z := by
  unfold planeH planeU planeV
  ring

end Cubic
end CentralSimpleAlgebrasAndCubics
