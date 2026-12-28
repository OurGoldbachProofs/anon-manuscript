import MalleConjectureAndStackyTamagawaSystems.MstPermClasses
import MalleConjectureAndStackyTamagawaSystems.MstPermWreathMinimum
import MalleConjectureAndStackyTamagawaSystems.MstLabelTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {X Y : Type*}

/-- Pushing through a surjection preserves the number of generated classes
if the elementary steps are detected downstairs and its fibers are connected. -/
theorem generatedOrbitReduction (r : X → X → Prop) (s : Y → Y → Prop)
    (f : X → Y) (hs : Function.Surjective f)
    (hr : ∀ x y, r x y ↔ s (f x) (f y))
    (hc : ∀ x y, f x = f y → Relation.EqvGen r x y) :
    orbitNumber (Relation.EqvGen.setoid r) = orbitNumber (Relation.EqvGen.setoid s) := by
  apply relabelOrbits _ _ f hs
  intro x y
  change Relation.EqvGen r x y ↔ Relation.EqvGen s (f x) (f y)
  constructor
  · intro h
    induction h with
    | rel a b h => exact .rel _ _ ((hr a b).mp h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  · suffices h : ∀ a b, Relation.EqvGen s a b → ∀ u v, f u = a → f v = b →
        Relation.EqvGen r u v from fun he => h _ _ he x y rfl rfl
    intro a b e
    induction e with
    | rel a b he =>
      rintro u v rfl rfl
      exact .rel _ _ ((hr u v).mpr he)
    | refl =>
      intro u v hu hv
      exact hc u v (hu.trans hv.symm)
    | symm _ _ _ ih =>
      intro u v hu hv
      exact .symm _ _ (ih v u hv hu)
    | trans _ b _ _ _ ih jh =>
      intro u v hu hv
      obtain ⟨w, hw⟩ := hs b
      exact .trans _ _ _ (ih u w hu hw) (jh w v hw hv)

variable {α : Type*} [Fintype α]

/-- Actual permutations of index d in a permutation subgroup. -/
abbrev indexLayer (A : Subgroup (Equiv.Perm α)) (d : ℕ) :=
  {u : Equiv.Perm α // u ∈ A ∧ permIndex u = d}

/-- The allowed exponents prescribe the image of the cyclotomic character. -/
def permPowerStep (A : Subgroup (Equiv.Perm α)) (d : ℕ) (K : ℕ → Prop)
    (x y : indexLayer A d) : Prop :=
  ∃ k, K k ∧ powerConjugate A y.val x.val k

noncomputable def permPowerCount (A : Subgroup (Equiv.Perm α)) (d : ℕ) (K : ℕ → Prop) : ℕ :=
  orbitNumber (Relation.EqvGen.setoid (permPowerStep A d K))

end MalleConjectureAndStackyTamagawaSystems
