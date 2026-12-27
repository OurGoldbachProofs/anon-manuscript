module

public import EffectiveMordellLangAndChabauty.PadicBudget
public import EffectiveMordellLangAndChabauty.PadicSharpness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty
noncomputable section

open Module

/-!
Countermodels to dropping the correction in the chart hypotheses.
These models concern local primitives and dimensions alone.
They do not claim realization by global curves.
-/

/-- Forgetting the last coordinate leaves an annihilator of dimension one. -/
def projectionRows (p r : ℕ) [Fact p.Prime] : LogConditions p (r + 1) r 1 where
  equations := LinearMap.funLeft ℚ_[p] ℚ_[p] Fin.castSucc
  reduction := by
    let A := LinearMap.funLeft ℚ_[p] ℚ_[p] (@Fin.castSucc r)
    have hs : Function.Surjective A :=
      LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castSucc_injective r)
    have he := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi, finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at he
    change finrank ℚ_[p] A.ker = 1
    omega

def orderDataOne {d : ℕ} (h : d = 0) : CanonicalSeries 1 d 1 where
  functions := {0}
  residual := {0}
  canonical := {0}
  genus := by simp
  constants := by simp
  subsystem := by simp
  riemannRoch := by simp [h]
  product := by simp

/-- Orders for degrees zero, one and two, chosen at an auxiliary point. -/
def orderDataTwo {d : ℕ} (h : d ≤ 2) : CanonicalSeries 2 d 1 where
  functions := Finset.range (1 + d / 2)
  residual := Finset.range (2 - (d + 1) / 2)
  canonical := Finset.range 2
  genus := Finset.card_range _
  constants := by simp
  subsystem := by rw [Finset.card_range]; omega
  riemannRoch := by rw [Finset.card_range, Finset.card_range]; omega
  product := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj ⊢
    omega

abbrev DyadicPoints := Fin 1 × ↥dyadicRoots
abbrev TriadicPoints := Fin 2 × ↥triadicRoots

def dyadicCharts : ChabautyCharts 2 1 0 1 DyadicPoints (Fin 1) where
  logs := projectionRows 2 0
  reduction := Prod.fst
  parameter := fun x ↦ x.2.val
  inside := fun x ↦ ((dyadicRootSet _).mp x.2.property).1
  separate := fun _ _ h₁ h₂ ↦ Prod.ext h₁ (Subtype.ext h₂)
  form := fun _ _ ↦ dyadicForm
  constant := fun _ _ ↦ 0
  order := fun _ _ ↦ 0
  reduced := fun _ _ ↦ dyadicOrder
  vanishes := fun _ _ x _ ↦ ((dyadicRootSet _).mp x.2.property).2
  series := by
    intro _ m hm
    let v := Classical.choice (logVector_exists (projectionRows 2 0) (by decide))
    exact orderDataOne (Finset.sum_eq_zero fun y _ ↦ Nat.eq_zero_of_le_zero (hm y v))

def triadicCharts : ChabautyCharts 3 2 1 1 TriadicPoints (Fin 2) where
  logs := projectionRows 3 1
  reduction := Prod.fst
  parameter := fun x ↦ x.2.val
  inside := fun x ↦ ((triadicRootSet _).mp x.2.property).1
  separate := fun _ _ h₁ h₂ ↦ Prod.ext h₁ (Subtype.ext h₂)
  form := fun _ _ ↦ triadicForm
  constant := fun _ _ ↦ 0
  order := fun _ _ ↦ 1
  reduced := fun _ _ ↦ triadicOrder
  vanishes := fun _ _ x _ ↦ ((triadicRootSet _).mp x.2.property).2
  series := by
    intro _ m hm
    let v := Classical.choice (logVector_exists (projectionRows 3 1) (by decide))
    apply orderDataTwo
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦ 1) (fun y _ ↦ hm y v)

theorem dyadicChartWall :
    (∑ y, baseOrder dyadicCharts y) = 0 ∧
    Nat.card DyadicPoints = 1 + 0 + deltaBudget 2 1 0 ∧
    1 + (2 * 1 - 2) < Nat.card DyadicPoints := by
  have hd := baseDegree dyadicCharts (by decide)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, dyadicCount, deltaBudget_zeroOrder]
  omega

theorem triadicChartWall :
    (∑ y, baseOrder triadicCharts y) = 2 ∧
    Nat.card TriadicPoints = 2 + 2 + deltaBudget 3 2 2 ∧
    2 + (2 * 2 - 2) < Nat.card TriadicPoints := by
  have hm (y) : baseOrder triadicCharts y = 1 := by
    obtain ⟨v, hv⟩ := baseOrder_attained triadicCharts (by decide) y
    exact hv.symm
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, triadicCount, deltaBudget_three 0]
  simp [hm]

#print axioms dyadicChartWall
#print axioms triadicChartWall

end
end EffectiveMordellLangAndChabauty
