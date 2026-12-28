import Mathlib.Data.Finsupp.SMul
import NoetherCalogeroMoserAndBrauerObstructions.NcmDivisor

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

variable (F)

theorem fractionDiv_realise (d : PrimeLabel A →₀ ℤ) :
    ∃ x : F, x ≠ 0 ∧ fractionDiv A x = d := by
  let H : AddSubgroup (PrimeLabel A →₀ ℤ) := {
    carrier := {v | ∃ x : F, x ≠ 0 ∧ fractionDiv A x = v}
    zero_mem' := by
      refine ⟨1,one_ne_zero, ?_⟩
      simpa only [map_one, polynomialDiv_unit isUnit_one] using fractionDiv_apply (A := A) (F := F) one_ne_zero
    add_mem' := by
      rintro u v ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x*y,mul_ne_zero hx hy,fractionDiv_mul A hx hy⟩
    neg_mem' := by
      rintro u ⟨x,hx,rfl⟩
      obtain ⟨a,b,ha,hb,rfl⟩ := fraction_presentation A hx
      have hf := IsFractionRing.injective A F
      refine ⟨algebraMap A F b / algebraMap A F a,
        div_ne_zero ((map_ne_zero_iff _ hf).mpr hb) ((map_ne_zero_iff _ hf).mpr ha), ?_⟩
      rw [fractionDiv_spec A hb ha, fractionDiv_spec A ha hb, neg_sub] }
  change d ∈ H
  induction d using Finsupp.induction with
  | zero => exact H.zero_mem
  | single_add p z f _ _ ih =>
    apply H.add_mem _ ih
    have hp : Finsupp.single p (1 : ℤ) ∈ H := by
      obtain ⟨p,hp⟩ := p
      obtain ⟨a,rfl⟩ := Associates.mk_surjective p
      have ha := irreducible_mk.mp hp
      exact ⟨algebraMap A F a,
        (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr ha.ne_zero,
        (fractionDiv_apply ha.ne_zero).trans (polynomialDiv_prime ha)⟩
    have he : z • Finsupp.single p (1 : ℤ) = Finsupp.single p z := by
      ext i
      rw [Finsupp.smul_apply]
      simp [Finsupp.single_apply, mul_ite]
    rw [← he]
    exact H.zsmul_mem hp z

end

end NoetherCalogeroMoserAndBrauerObstructions
