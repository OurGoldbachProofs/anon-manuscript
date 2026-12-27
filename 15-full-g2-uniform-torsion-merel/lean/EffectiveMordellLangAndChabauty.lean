module

public import EffectiveMordellLangAndChabauty.ConeArithmetic
public import EffectiveMordellLangAndChabauty.ConeObstructions
public import EffectiveMordellLangAndChabauty.ConeSharpCounts
public import EffectiveMordellLangAndChabauty.ConeTranslation
public import EffectiveMordellLangAndChabauty.PadicModels
public import EffectiveMordellLangAndChabauty.PadicPrimitive
public import EffectiveMordellLangAndChabauty.PadicReduction
public import EffectiveMordellLangAndChabauty.SharpReductions
public import EffectiveMordellLangAndChabauty.ToricHeight
public import EffectiveMordellLangAndChabauty.TorusDichotomy

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

variable {p g r w : ℕ} [Fact p.Prime] {L E : ℂ → ℂ}
  {X Y : Type*} [Fintype Y]

/-- The reduced annihilator has the predicted dimension. -/
theorem reducedAnnihilator (A : LogConditions p g r w) :
    Module.finrank (ZMod p) (reducedSystem A.equations.ker) = w ∧ g ≤ r + w :=
  ⟨(reductionDimension _).trans A.reduction, annihilatorDimension A⟩

/-- Counting with the full discrete correction, including residue characteristic two. -/
theorem stollFromAnalyticOrder (C : ChabautyCharts p g r w X Y)
    (B : StrongBSD r L E) (h : analyticOrderAt L 1 < g) :
    Finite X ∧ Nat.card X ≤ Fintype.card Y + 2 * r + deltaBudget p (Fintype.card Y) (2 * r) :=
  stollBudget C (rankBelowGenus B h)

#print axioms reducedAnnihilator
#print axioms stollFromAnalyticOrder

end EffectiveMordellLangAndChabauty
