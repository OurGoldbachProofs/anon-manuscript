import CondensedCrown.EndDigits
import Mathlib.NumberTheory.Padics.RingHoms

/-! Identify the scalar ring with the ordinary p-adic integers. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCondensed.Light LiquidNullSequence CondensedAnalytic.LiquidTheory
open CondensedDeep CondensedDeepExt CondensedFrontier
open CondensedApex.Corona CondensedZenith.Endomorphism
namespace CondensedCrown.Corona
local notation "A" => LightCondAb
local notation "Z" => (𝟙_ LightCondAb)
attribute [local instance] copies_limits copies_colimits power_add onto_epi
variable {p : ℕ}


open CondensedDeepExt.Crt

lemma power_place (p n : ℕ) : place (fixedBase p) n ∣ p^n := dvd_of_eq (place_power _ _)

def finiteScalar (p n : ℕ) : Scalar p →+* ZMod (p^n) :=
  (red (dvd_of_eq (place_power p n).symm)).comp (digit p n)

lemma finite_reduction (p : ℕ) (i j : ℕ) (h : i ≤ j) :
    (ZMod.castHom (pow_dvd_pow p h) _).comp (finiteScalar p j) = finiteScalar p i := by
  ext f
  simp only [finiteScalar,RingHom.comp_apply,digit_spec]
  change red _ (red _ _) = red _ _
  rw [red_comp]
  exact red_independent _ _ _ _


def scalarPadic (p : ℕ) [Fact p.Prime] : Scalar p →+* ℤ_[p] :=
  PadicInt.lift (finite_reduction p)

lemma scalarPadic_mod [Fact p.Prime] (n : ℕ) (f : Scalar p) :
    PadicInt.toZModPow n (scalarPadic p f) = finiteScalar p n f :=
  DFunLike.congr_fun (PadicInt.lift_spec (finite_reduction p) n) f

lemma recover_digit (n : ℕ) (f : Scalar p) :
    red (power_place p n) (finiteScalar p n f) = digit p n f := by
  rw [finiteScalar,RingHom.comp_apply,red_comp,red_self]

lemma scalarPadic_inj (p : ℕ) [Fact p.Prime] : Function.Injective (scalarPadic p) := by
  intro f g h
  apply digit_ext (Fact.out : p.Prime).two_le
  intro n
  rw [← recover_digit,← recover_digit n g,← scalarPadic_mod,← scalarPadic_mod n g,h]

lemma scalarPadic_onto (p : ℕ) [Fact p.Prime] : Function.Surjective (scalarPadic p) := by
  intro x
  let y (n : ℕ) := red (power_place p n) (PadicInt.toZModPow n x)
  have hy (n : ℕ) : transition (fixedBase p) n (y (n+1)) = y n := by
    change red (place_chain _ _) (red _ _) = red _ _
    have e : red (pow_dvd_pow p (Nat.le_succ n)) (PadicInt.toZModPow (n+1) x) =
        PadicInt.toZModPow n x :=
      DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.le_succ n)) x
    rw [← e,red_comp,red_comp]
  obtain ⟨f,hf⟩ := compatible_scalar (Fact.out : p.Prime).two_le y hy
  refine ⟨f,PadicInt.ext_of_toZModPow.mp (fun n => ?_)⟩
  rw [scalarPadic_mod,finiteScalar,RingHom.comp_apply,hf]
  unfold y
  rw [red_comp,red_self]

def scalars (p : ℕ) [Fact p.Prime] : Scalar p ≃+* ℤ_[p] :=
  RingEquiv.ofBijective (scalarPadic p) ⟨scalarPadic_inj p,scalarPadic_onto p⟩

end CondensedCrown.Corona
