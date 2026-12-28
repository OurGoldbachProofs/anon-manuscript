import NoetherCalogeroMoserAndBrauerObstructions.NcmPrimes
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Associates
open scoped Classical
variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]

theorem fraction_presentation (A : Type*) [CommRing A] [IsDomain A]
    [Algebra A F] [IsFractionRing A F] {x : F} (hx : x ≠ 0) :
    ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ x = algebraMap A F a / algebraMap A F b := by
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective A x
  exact ⟨a,b,fun h => hx (by rw [← e,h,map_zero,zero_div]),
    fun h => hx (by rw [← e,h,map_zero,div_zero]),e.symm⟩

theorem fraction_divisor_exists (x : F) :
    ∃ d : PrimeLabel A →₀ ℤ, ∀ a b : A, a ≠ 0 → b ≠ 0 →
      x = algebraMap A F a / algebraMap A F b → d = polynomialDiv a - polynomialDiv b := by
  by_cases hx : x = 0
  · refine ⟨0, fun a b ha hb h => ?_⟩
    have hf := IsFractionRing.injective A F
    exact (div_ne_zero ((map_ne_zero_iff _ hf).mpr ha) ((map_ne_zero_iff _ hf).mpr hb)
      (h.symm.trans hx)).elim
  obtain ⟨a,b,ha,hb,rfl⟩ := fraction_presentation A hx
  refine ⟨polynomialDiv a - polynomialDiv b, fun c d hc hd h => ?_⟩
  have hf := IsFractionRing.injective A F
  have he : a * d = c * b := by
    apply hf
    rw [map_mul, map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff _ hf).mpr hb) ((map_ne_zero_iff _ hf).mpr hd)).mp h
  rw [sub_eq_sub_iff_add_eq_add, ← polynomialDiv_mul ha hd, ← polynomialDiv_mul hc hb, he]

def fractionDiv (A : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Algebra A F] [IsFractionRing A F] (x : F) : PrimeLabel A →₀ ℤ :=
  (fraction_divisor_exists (A := A) x).choose

theorem fractionDiv_spec (A : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Algebra A F] [IsFractionRing A F] {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    fractionDiv A (algebraMap A F a / algebraMap A F b) =
    polynomialDiv a - polynomialDiv b :=
  (fraction_divisor_exists (A := A) _).choose_spec a b ha hb rfl

theorem fractionDiv_apply {a : A} (h : a ≠ 0) :
    fractionDiv A (algebraMap A F a) = polynomialDiv a := by
  simpa only [map_one, div_one, polynomialDiv_unit isUnit_one, sub_zero] using
    fractionDiv_spec (F := F) A h one_ne_zero

theorem fractionDiv_mul (A : Type*) [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Algebra A F] [IsFractionRing A F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    fractionDiv A (x*y) = fractionDiv A x + fractionDiv A y := by
  obtain ⟨a,b,ha,hb,rfl⟩ := fraction_presentation A hx
  obtain ⟨c,d,hc,hd,rfl⟩ := fraction_presentation A hy
  rw [div_mul_div_comm, ← map_mul, ← map_mul, fractionDiv_spec A (mul_ne_zero ha hc)
    (mul_ne_zero hb hd), fractionDiv_spec A ha hb, fractionDiv_spec A hc hd,
    polynomialDiv_mul ha hc, polynomialDiv_mul hb hd]
  abel

end

end NoetherCalogeroMoserAndBrauerObstructions
