module

public import MumfordTateCycleLifting.MtlInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

/-- Lie invariants of End(End(W)), without a choice of basis. -/
def fixedSpace (h : Submodule K (Module.End K W)) : Submodule K (Fourth K W) where
  carrier := {P | AdFixed h P}
  zero_mem' := by
    intro x _ y
    simp
  add_mem' := by
    intro P Q hp hq x hx y
    change AdFixed h P at hp
    change AdFixed h Q at hq
    simp only [LinearMap.add_apply, hp x hx y, hq x hx y, mul_add, add_mul]
    abel
  smul_mem' := by
    intro t P hp x hx y
    change AdFixed h P at hp
    simp only [LinearMap.smul_apply, hp x hx y, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- It suffices to test the single chosen projection. -/
theorem projector_rigidity (a : LieComparison K W) (h : AdFixed a.large a.projection) :
    a.small = a.large := by
  refine le_antisymm a.inclusion ?_
  intro y hy
  have hc : ∀ x ∈ a.small, x * (y - a.projection y) = (y - a.projection y) * x := by
    intro x hx
    have hu := h y hy x
    rw [a.retract x hx] at hu
    have hm : y * x - x * y ∈ a.small := by rw [← hu]; exact a.image _
    have he := a.fixed x hx y
    rw [a.retract _ (show x * y - y * x ∈ a.small from by
      rw [← neg_sub]; exact a.small.neg_mem hm)] at he
    rw [mul_sub, sub_mul]
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  have hk := a.centre _ (a.large.sub_mem hy (a.inclusion (a.image y))) (a.commutant _ hc)
  simpa using a.small.add_mem hk (a.image y)

theorem quartic_separator (a : LieComparison K W) (hne : a.small ≠ a.large) :
    a.projection ∈ fixedSpace a.small ∧ a.projection ∉ fixedSpace a.large :=
  ⟨a.fixed, fun h => hne (projector_rigidity a h)⟩

theorem quartic_strict (a : LieComparison K W) (hne : a.small ≠ a.large) :
    fixedSpace a.large < fixedSpace a.small := by
  refine lt_of_le_not_ge ?_ ?_
  · intro P hP x hx y
    exact (show AdFixed a.large P from hP) x (a.inclusion hx) y
  · intro h
    exact (quartic_separator a hne).2 (h a.fixed)

theorem quartic_dimension_gap [FiniteDimensional K W] (a : LieComparison K W)
    (hne : a.small ≠ a.large) :
    Module.finrank K (fixedSpace a.large) < Module.finrank K (fixedSpace a.small) :=
  Submodule.finrank_lt_finrank_of_lt (quartic_strict a hne)

end MumfordTateCycleLifting
