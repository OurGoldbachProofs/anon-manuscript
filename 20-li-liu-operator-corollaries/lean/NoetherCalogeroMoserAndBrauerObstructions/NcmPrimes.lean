import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import Mathlib.Data.Finsupp.Multiset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Associates
open scoped Classical
variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]

abbrev PrimeLabel (A : Type*) [CommRing A] := {d : Associates A // Irreducible d}

def primeLabel {p : A} (hp : Irreducible p) : PrimeLabel A :=
  ⟨Associates.mk p, irreducible_mk.mpr hp⟩

def polynomialDiv (a : A) : PrimeLabel A →₀ ℤ :=
  Finsupp.mapRange (fun m : ℕ => (m : ℤ)) rfl (Multiset.toFinsupp (factors' a))

theorem polynomialDiv_mul {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    polynomialDiv (a * b) = polynomialDiv a + polynomialDiv b := by
  have h := factors_mul (Associates.mk a) (Associates.mk b)
  rw [mk_mul_mk, factors_mk _ (mul_ne_zero ha hb), factors_mk _ ha, factors_mk _ hb,
    ← FactorSet.coe_add] at h
  have he : factors' (a * b) = factors' a + factors' b := WithTop.coe_injective h
  ext p
  simp [polynomialDiv, he]

omit [IsDomain A] in
theorem polynomialDiv_associated {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    polynomialDiv a = polynomialDiv b ↔ Associated a b := by
  refine ⟨fun h => ?_, fun h => by simp only [polynomialDiv, factors'_cong h]⟩
  have he : factors' a = factors' b := by
    ext p
    simpa [polynomialDiv, Multiset.toFinsupp_apply] using DFunLike.congr_fun h p
  rw [← mk_eq_mk_iff_associated, ← factors_prod (Associates.mk a),
    ← factors_prod (Associates.mk b), factors_mk _ ha, factors_mk _ hb, he]

theorem polynomialDiv_unit {a : A} (ha : IsUnit a) : polynomialDiv a = 0 := by
  have e : polynomialDiv 1 = (0 : PrimeLabel A →₀ ℤ) := by
    have h := polynomialDiv_mul (A := A) one_ne_zero one_ne_zero
    rwa [one_mul, left_eq_add] at h
  rw [(polynomialDiv_associated ha.ne_zero one_ne_zero).mpr (associated_one_iff_isUnit.mpr ha), e]

theorem polynomialDiv_prime {p : A} (hp : Irreducible p) :
    polynomialDiv p = Finsupp.single (primeLabel hp) 1 := by
  have h := factors_self (irreducible_mk.mpr hp)
  rw [factors_mk p hp.ne_zero] at h
  have he : factors' p = {primeLabel hp} := WithTop.coe_injective h
  simp [polynomialDiv, he, Finsupp.mapRange_single]

end

end NoetherCalogeroMoserAndBrauerObstructions
