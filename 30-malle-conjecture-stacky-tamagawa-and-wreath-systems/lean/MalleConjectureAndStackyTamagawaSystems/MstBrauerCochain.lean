import Mathlib.GroupTheory.Index

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G A : Type*} [Group G] [AddCommGroup A]

def normalizedTwoCocycle (c : G → G → A) : Prop :=
  (∀ x, c 1 x = 0) ∧ (∀ x, c x 1 = 0) ∧
    ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z)

def coboundaryOn (c : G → G → A) (s : Set G) : Prop :=
  ∃ b : G → A, ∀ x ∈ s, ∀ y ∈ s, c x y = b x + b y - b (x*y)

def bogomolovWitness (c : G → G → A) : Prop :=
  normalizedTwoCocycle c ∧ ¬coboundaryOn c Set.univ ∧
    ∀ s : Set G, (∀ x ∈ s, ∀ y ∈ s, x*y = y*x) → coboundaryOn c s

theorem coboundarySymmetry {c : G → G → A} {s : Set G} (hc : coboundaryOn c s)
    {x y : G} (hx : x ∈ s) (hy : y ∈ s) (e : x*y = y*x) : c x y = c y x := by
  obtain ⟨b,h⟩ := hc
  rw [h x hx y hy,h y hy x hx,add_comm (b x),e]

end MalleConjectureAndStackyTamagawaSystems
