import NoetherCalogeroMoserAndBrauerObstructions.NcmBWallWang

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable {J : Type*}

/-- The lattice of integral divisors fixed under a permutation. -/
def wangFixed (σ : J ≃ J) : AddSubgroup (J →₀ ℤ) where
  carrier := { x | ∀ i, x (σ i) = x i }
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy i
    rw [Finsupp.add_apply, Finsupp.add_apply, hx i, hy i]
  neg_mem' := by
    intro x hx i
    rw [Finsupp.neg_apply, Finsupp.neg_apply, hx i]

theorem wangFixed_mem (σ : J ≃ J) (x : J →₀ ℤ) :
    x ∈ wangFixed σ ↔ ∀ i, x (σ i) = x i := Iff.rfl

theorem wangFixed_apply {σ : J ≃ J} (x : wangFixed σ) (i : J) :
    x.val (σ i) = x.val i := x.property i

variable [MulAction (ZMod 8)ˣ J]

/-- Transport along a commuting permutation preserves the divisor lattice. -/
noncomputable def wangFixedShift (σ : J ≃ J) (hs : ∀ (g : (ZMod 8)ˣ) i, σ (g • i) = g • σ i)
    (g : (ZMod 8)ˣ) (x : wangFixed σ) : wangFixed σ :=
  ⟨g • x.val, by
    intro i
    rw [Finsupp.comapSMul_apply, Finsupp.comapSMul_apply, ← hs, wangFixed_apply]⟩

theorem wangFixedShift_val (σ : J ≃ J) (hs : ∀ (g : (ZMod 8)ˣ) i, σ (g • i) = g • σ i)
    (g : (ZMod 8)ˣ) (x : wangFixed σ) : (wangFixedShift σ hs g x).val = g • x.val := rfl

end NoetherCalogeroMoserAndBrauerObstructions
