module

public import MumfordTateCycleLifting.MtlProjector
public import MumfordTateCycleLifting.MtlRanks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

variable {S K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem projector_lift (a : FourthComparison S K W)
    (h : a.groups.projection ∈ Submodule.span K a.tensors.cycles.generic) :
    a.groups.small = a.groups.large ∧ a.ogus := by
  have he := projector_rigidity a.groups (a.fromHodge _ (a.tensors.cycleHodge h))
  exact ⟨he, a.chen he⟩

theorem projector_support [TopologicalSpace (Fourth K W)] (a : FourthComparison S K W)
    (hc : IsClosed (Submodule.span K a.tensors.cycles.generic : Set (Fourth K W)))
    (h : BoundedSupport a.tensors.cycles a.groups.projection) :
    a.groups.small = a.groups.large ∧ a.ogus :=
  projector_lift a (approximate_lift _ hc h)

theorem strict_forces_escape [TopologicalSpace (Fourth K W)] (a : FourthComparison S K W)
    (hc : IsClosed (Submodule.span K a.tensors.cycles.generic : Set (Fourth K W)))
    (h : a.groups.small ≠ a.groups.large) :
    a.groups.projection ∈ a.tensors.tate ∧
    (∀ s, a.groups.projection ∈ a.tensors.frobeniusFixed s) ∧
    ¬ BoundedSupport a.tensors.cycles a.groups.projection := by
  have ht := a.toTate _ a.groups.fixed
  exact ⟨ht, fun s => a.tensors.specializes s ht, fun b => h (projector_support a hc b).1⟩

theorem local_without_uniformity [TopologicalSpace (Fourth K W)] (a : FourthComparison S K W)
    (hc : IsClosed (Submodule.span K a.tensors.cycles.generic : Set (Fourth K W)))
    (ht : FibreTate a.tensors) (h : a.groups.small ≠ a.groups.large) :
    (∀ s, a.groups.projection ∈ Submodule.span K (⋃ d, a.tensors.cycles.localGen s d)) ∧
    ¬ BoundedSupport a.tensors.cycles a.groups.projection := by
  obtain ⟨_, hv, hb⟩ := strict_forces_escape a hc h
  exact ⟨fun s => ht s (hv s), hb⟩

variable {V : Bidegree → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]

/-- No implication from group equality to algebraicity is needed here.
The tensor test only uses one summand of the (4,2) row. -/
theorem all_powers (a : FourthComparison S K W) (b : ∀ i, Realizations S K (V i))
    (j : Fourth K W →ₗ[K] V (4,2))
    (jt : ∀ P ∈ a.tensors.tate, j P ∈ (b (4,2)).tate)
    (jh : ∀ P, j P ∈ (b (4,2)).hodge → P ∈ a.tensors.hodge)
    (h : AllSupportRanks b) :
    a.groups.small = a.groups.large ∧ a.ogus ∧
    ∀ i, Submodule.span K (b i).cycles.generic = (b i).tate ∧ (b i).hodge = (b i).tate := by
  have he (i : Bidegree) := rank_suffices (b i) (h i)
  have eq (i : Bidegree) : (b i).hodge = (b i).tate :=
    le_antisymm (b i).absoluteHodge (by
      rw [← he i]
      exact (b i).cycleHodge)
  have hj := jt _ (a.toTate _ a.groups.fixed)
  rw [← eq (4,2)] at hj
  have ha := projector_rigidity a.groups (a.fromHodge _ (jh _ hj))
  exact ⟨ha, a.chen ha, fun i => ⟨he i, eq i⟩⟩

end MumfordTateCycleLifting
