import AlgebraicLifting.PolytopeEuler.Exposed
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Coefficient differentiation on rational functions in characteristic two.
Every fraction has a square denominator, which is constant under differentiation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem
open Finset MvPolynomial
open scoped Classical

variable {σ K : Type} [Field K]

structure Diff (K : Type) [CommRing K] extends K →+ K where
  rule : ∀ a b, toAddMonoidHom (a*b) = toAddMonoidHom a * b + a * toAddMonoidHom b

namespace Diff

theorem square [CharP K 2] (D : Diff K) (a : K) : D.toAddMonoidHom (a^2) = 0 := by
  rw [sq,D.rule,mul_comm a,CharTwo.add_self_eq_zero]

variable {A : Type} [CommRing A] [IsDomain A] [CharP A 2] [Algebra A K] [IsFractionRing A K]

theorem lift (d : Diff A) (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] :
    ∃ D : Diff K, ∀ a, D.toAddMonoidHom (algebraMap A K a) =
      algebraMap A K (d.toAddMonoidHom a) := by
  let f := algebraMap A K
  have frac (x : K) : ∃ a b : A, f b ≠ 0 ∧ f a = f b ^ 2 * x := by
    obtain ⟨u,v,hv,rfl⟩ := IsFractionRing.div_surjective A x
    have h : f v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
      (nonZeroDivisors.ne_zero hv)
    exact ⟨u*v,v,h,by rw [map_mul]; change f u * f v = f v ^ 2 * (f u / f v); field_simp⟩
  choose a b nz hab using frac
  let g (x : K) := f (d.toAddMonoidHom (a x)) / (f (b x))^2
  have sqrule (u v : A) : d.toAddMonoidHom (u*v^2) = d.toAddMonoidHom u * v^2 := by
    rw [d.rule,sq v,d.rule v v,mul_comm v (d.toAddMonoidHom v),CharTwo.add_self_eq_zero,mul_zero,add_zero]
  have rule (x : K) (u v : A) (_h : f v ≠ 0) (e : f u = f v ^ 2 * x) :
      g x * f v^2 = f (d.toAddMonoidHom u) := by
    have hh : a x * v^2 = u * (b x)^2 := by
      apply IsFractionRing.injective A K
      change f _ = f _
      rw [map_mul,map_mul,map_pow,map_pow,hab,e]
      ring
    have h' := congrArg f (congrArg d.toAddMonoidHom hh)
    rw [sqrule,sqrule,map_mul,map_pow,map_mul,map_pow] at h'
    unfold g
    rw [div_mul_eq_mul_div,h',mul_div_cancel_right₀ _ (pow_ne_zero _ (nz x))]
  have ext (x : A) : g (f x) = f (d.toAddMonoidHom x) := by
    simpa using rule (f x) x 1 (by simp) (by simp)
  have zero : g 0 = 0 := by simpa using ext 0
  have add (x y : K) : g (x + y) = g x + g y := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (show f (b x*b y) ≠ 0 by
      rw [map_mul]; exact mul_ne_zero (nz _) (nz _)))
    rw [rule _ (a x*b y^2+a y*b x^2) _ (by rw [map_mul]; exact mul_ne_zero (nz _) (nz _))
      (by simp only [map_add,map_mul,map_pow,hab]; ring),map_add,sqrule,sqrule,map_add]
    simp only [map_mul,map_pow,← rule x _ _ (nz x) (hab x),← rule y _ _ (nz y) (hab y)]
    ring
  have mul (x y : K) : g (x*y) = g x*y + x*g y := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (show f (b x*b y) ≠ 0 by
      rw [map_mul]; exact mul_ne_zero (nz _) (nz _)))
    rw [rule _ (a x*a y) _ (by rw [map_mul]; exact mul_ne_zero (nz _) (nz _))
      (by simp only [map_mul,hab]; ring),d.rule,map_add]
    simp only [map_mul,hab,← rule x _ _ (nz x) (hab x),← rule y _ _ (nz y) (hab y)]
    ring
  exact ⟨⟨⟨⟨g,zero⟩,add⟩,mul⟩,ext⟩

end Diff
end AlgebraicLifting.GTheorem
