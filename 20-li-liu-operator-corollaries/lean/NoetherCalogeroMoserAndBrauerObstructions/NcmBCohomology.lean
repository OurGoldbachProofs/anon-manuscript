import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

/-- The additive model of the divisible torsion coefficient group ℚ/ℤ. -/
abbrev BrauerPhase := AddCircle (1 : ℚ)

variable {G : Type} [Group G]

/-- A bicyclic subgroup, allowing one or both generators to be the identity. -/
def IsBicyclicSubgroup (H : Subgroup G) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
  ∃ x y : G, H = Subgroup.closure {x,y}

/-- Inhomogeneous cocycle identity with constant coefficients. -/
def IsPhaseCocycle (c : G → G → BrauerPhase) : Prop :=
  ∀ x y z, c x y + c (x * y) z = c y z + c x (y * z)

/-- Restriction of a cochain to a subgroup lies in the coboundaries there.
The witness is extended arbitrarily away from the subgroup. -/
def SplitsOnSubgroup (c : G → G → BrauerPhase) (H : Subgroup G) : Prop :=
  ∃ f : G → BrauerPhase, ∀ x ∈ H, ∀ y ∈ H, c x y = f x + f y - f (x*y)

/-- Cocycles in the inverse image of the common kernel of bicyclic restrictions. -/
def unramifiedCocycles (G : Type) [Group G] : AddSubgroup (G → G → BrauerPhase) where
  carrier := { c | IsPhaseCocycle c ∧ ∀ H, IsBicyclicSubgroup H → SplitsOnSubgroup c H }
  zero_mem' := by
    refine ⟨fun _ _ _ => rfl, fun _ _ => ⟨fun _ => 0, ?_⟩⟩
    intros
    simp
  add_mem' := by
    rintro c d ⟨hc,hc'⟩ ⟨hd,hd'⟩
    constructor
    · intro x y z
      simp only [Pi.add_apply, add_add_add_comm (c x y) (d x y), hc x y z, hd x y z]
      abel
    · intro H hH
      obtain ⟨f,hf⟩ := hc' H hH
      obtain ⟨g,hg⟩ := hd' H hH
      refine ⟨f+g, fun x hx y hy => ?_⟩
      simp only [Pi.add_apply, hf x hx y hy, hg x hx y hy]
      abel
  neg_mem' := by
    rintro c ⟨hc,hc'⟩
    constructor
    · intro x y z
      simp only [Pi.neg_apply, ← neg_add, hc x y z]
    · intro H hH
      obtain ⟨f,hf⟩ := hc' H hH
      refine ⟨-f, fun x hx y hy => ?_⟩
      simp only [Pi.neg_apply, hf x hx y hy]
      abel

/-- The global coboundary map lands in the common restriction kernel. -/
def phaseCoboundary (G : Type) [Group G] : (G → BrauerPhase) →+ unramifiedCocycles G where
  toFun f := ⟨fun x y => f x + f y - f (x*y), by
    refine ⟨?_,fun _ _ => ⟨f, fun _ _ _ _ => rfl⟩⟩
    intro x y z
    simp only [mul_assoc]
    abel⟩
  map_zero' := by
    ext x y
    change (0 : BrauerPhase) + 0 - 0 = 0
    simp
  map_add' f g := by
    ext x y
    change (f x + g x) + (f y + g y) - (f (x*y) + g (x*y)) =
      (f x + f y - f (x*y)) + (g x + g y - g (x*y))
    abel

/-- Bogomolov multiplier in the cocycle presentation of the kernel in H². -/
abbrev BogomolovMultiplier (G : Type) [Group G] :=
  unramifiedCocycles G ⧸ (phaseCoboundary G).range

theorem bogomolov_zero_iff (c : unramifiedCocycles G) :
    (QuotientAddGroup.mk c : BogomolovMultiplier G) = 0 ↔
    ∃ f : G → BrauerPhase, ∀ x y, c.val x y = f x + f y - f (x*y) := by
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f, fun _ _ => rfl⟩
  · rintro ⟨f,hf⟩
    exact ⟨f, Subtype.ext (funext fun x => funext fun y => (hf x y).symm)⟩

end NoetherCalogeroMoserAndBrauerObstructions
