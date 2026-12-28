import MalleConjectureAndStackyTamagawaSystems.MstPermScalarOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {n p : ℕ} [NeZero n] [Fact p.Prime]

theorem setoid_generated {X : Type*} (s : Setoid X) :
    Relation.EqvGen.setoid (fun x y => s x y) = s := by
  apply Setoid.ext
  intro x y
  refine ⟨?_, fun h => Relation.EqvGen.rel x y h⟩
  intro h
  change Relation.EqvGen _ _ _ at h
  induction h with
  | rel _ _ h => exact h
  | refl a => exact s.refl' a
  | symm _ _ _ ih => exact s.symm' ih
  | trans _ _ _ _ _ ih jh => exact s.trans' ih jh

theorem permPowerCount_cyclic (he : n.minFac = p) (U : Subgroup (ZMod p)ˣ) :
    permPowerCount (translationGroup (ZMod n)) (n - n / p) (residuePowers U) =
      primeLabels p U := by
  have h := generatedOrbitReduction (fun u v : (ZMod p)ˣ => powerRelation U u v)
    (permPowerStep (translationGroup (ZMod n)) (n - n / p) (residuePowers U))
    (torsionLayer he) (torsionLayer_bijective he).surjective
    (fun u v => (torsionLayer_step he U u v).symm)
    (fun _ _ e => (torsionLayer_bijective he).injective e ▸ Relation.EqvGen.refl _)
  rw [setoid_generated] at h
  exact h.symm

theorem cyclicLayer_card (he : n.minFac = p) :
    Nat.card (indexLayer (translationGroup (ZMod n)) (n - n / p)) = p - 1 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (torsionLayer_bijective he)), Nat.card_units,
    Nat.card_eq_fintype_card, ZMod.card]

end MalleConjectureAndStackyTamagawaSystems
