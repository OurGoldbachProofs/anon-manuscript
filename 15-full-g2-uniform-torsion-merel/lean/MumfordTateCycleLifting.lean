module

public import MumfordTateCycleLifting.MtlAssembly
public import MumfordTateCycleLifting.MtlCatalogue
public import MumfordTateCycleLifting.MtlCayley
public import MumfordTateCycleLifting.MtlCollision
public import MumfordTateCycleLifting.MtlEscape
public import MumfordTateCycleLifting.MtlFactors
public import MumfordTateCycleLifting.MtlRoots
public import MumfordTateCycleLifting.MtlTen
public import MumfordTateCycleLifting.MtlWeights
public import MumfordTateCycleLifting.MtlWidths

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

/-- The dimension calculation for any isotypic symplectic entry of
the simple-factor table, including the first non-exceptional even case
above the fourfold range. -/
theorem certified_window {g m : ℕ} (lo : 5 ≤ g) (hi : g ≤ 64)
    (f : Factor) (hf : admissible f)
    (hp : tensorSign (polarization f) m = .negative) (hd : 2 * g = dimension f ^ m)
    (hn : ¬ (m = 1 ∧ standard f)) : g = 10 ∨ g = 16 ∨ g = 32 ∨ g = 64 :=
  (pink_5_to_64 lo hi).mp (by_contra fun h => hn (strong_elimination f hf hp hd h))

theorem two_distinct_failures :
    (Cube.forms Cube.small = Cube.forms Cube.large ∧
     Cube.quartics Cube.large < Cube.quartics Cube.small) ∧
    FibreTate Escape.realization ∧ ¬ UniformCycleDegreeBound Escape.realization :=
  ⟨⟨Cube.forms_equal, Cube.strict_quartics⟩, Escape.all_fibres, Escape.actual_gap.2.2.2⟩

end MumfordTateCycleLifting
