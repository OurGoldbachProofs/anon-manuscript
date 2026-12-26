import AlgebraicLifting.LogConcave.PolarSupport

/-! A symmetric extension of mixed volume to the full space of support
numbers, supported on tuples of walls incident with a common vertex. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}


theorem chamberPolar [DecidableEq ρ] [Fintype ρ] (D : Chamber n ρ) (hc : D.C.Nonempty) :
    Nonempty (ChamberPolar D) := by
  refine ⟨⟨Polar.form hc,fun _ hv => Polar.value_cone hc hv,Polar.value_perm hc,
    ?_,fun _ hh I => Polar.value_support hc hh I⟩⟩
  intro v j x
  exact Polar.delta_translate D _ v j x

end AlgebraicLifting.LogConcave
