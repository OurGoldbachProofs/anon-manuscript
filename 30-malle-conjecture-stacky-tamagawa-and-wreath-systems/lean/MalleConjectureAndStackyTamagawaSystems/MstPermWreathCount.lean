import MalleConjectureAndStackyTamagawaSystems.MstPermLayerEquiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {A : Subgroup (Equiv.Perm α)} {H : Subgroup (Equiv.Perm β)} {d : ℕ}

/-- With a transitive top, conjugation and allowed powers on the minimal
layer of the full wreath product have the same orbits as in the base. -/
theorem permPowerCount_wreath (hd : IsPermMinimum A d) (hh : PermTransitive H)
    {K : ℕ → Prop} (hk : K 1) :
    permPowerCount (blockGroup A H) d K = permPowerCount A d K := by
  classical
  let e := blockLayerEquiv hd H
  let f := fun x => (e.symm x).2
  have hs : Function.Surjective f := by
    intro v
    exact ⟨e (Classical.arbitrary β, v), by simp [f]⟩
  have hr : ∀ x y, permPowerStep (blockGroup A H) d K x y ↔ permPowerStep A d K (f x) (f y) := by
    intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [f, Equiv.symm_apply_apply]
    exact insertLayer_step hd hh K x y
  apply generatedOrbitReduction _ _ f hs hr
  intro x y h
  apply Relation.EqvGen.rel
  rw [hr, h]
  exact ⟨1, hk, 1, A.one_mem, by simp⟩

end MalleConjectureAndStackyTamagawaSystems
