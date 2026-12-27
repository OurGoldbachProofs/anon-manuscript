module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmAssembly
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmPillaiUniform
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmOscillation
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmBijection
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRationalChecks
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmBlockCount
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRelaxed
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmAlgebraic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem main_results (a : TheoremA) (d : DicksonPillaiNiven) :
    (∀ k : ℕ, tow 5 (10^15*4) ≤ k → IdealWaring k) ∧
    (∀ x : ℝ, 0 < x → 1/3 ≤ oscillation 3 2 x) ∧ Set.Countable {x | ZNumber x} :=
  ⟨fun _ => ideal_waring_of_effective_abc a d,fun _ => three_halves_oscillation,z_countable⟩

end Iwm
