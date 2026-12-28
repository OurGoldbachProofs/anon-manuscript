import LabuteMildnessAndTameGaloisSystems.LmtDoubleFan
import LabuteMildnessAndTameGaloisSystems.LmtLightWeights
import LabuteMildnessAndTameGaloisSystems.LmtRealHubs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

theorem augmented_pair {A : Type} [DecidableEq A] [Fintype A] {a b : A} (h : b ≠ a)
    (K : Type) [Field K] (S : A → Bool → K) (hs : S b true ≠ 0) :
    RealRigid (doubleStar K a) S ∧
    StronglyFree (commutingRules K (hubWeight 2) (fun i => (fanPair a b i).1)
      (fun i => (fanPair a b i).2)) :=
  ⟨real_two a b h S hs,two_fan_anick h K _ (hub_positive (by decide))⟩

end LabuteMildnessAndTameGaloisSystems

end
