module

public import EffectiveMordellLangAndChabauty.PadicBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

/-- A Weierstrass model or an odd degree hyperelliptic model, each with
its unique point over infinity. -/
def withInfinity {K : Type} [Zero K] (f : K → K → K) : Set (Option (K × K)) :=
  Set.ofPred fun
  | none => True
  | some (x,y) => f x y = 0

def conductorFifteen {K : Type} [CommRing K] (x y : K) : K :=
  y^2 + x*y + y - (x^3 + x^2 - 10*x - 10)

def grantCurve {K : Type} [CommRing K] (x y : K) : K :=
  y^2 - x*(x-1)*(x-2)*(x-5)*(x-6)

def knownEight : Finset (Option (ℚ × ℚ)) :=
  {none, some (-2,3), some (-2,-2), some (-1,0), some (3,-2),
    some (-13/4,9/8), some (8,18), some (8,-27)}

def knownTen : Finset (Option (ℚ × ℚ)) :=
  {none, some (0,0), some (1,0), some (2,0), some (5,0), some (6,0),
    some (3,6), some (3,-6), some (10,120), some (10,-120)}

theorem dyadicEight : knownEight.card = 8 ∧
    (knownEight : Set (Option (ℚ × ℚ))) ⊆ withInfinity conductorFifteen := by
  constructor
  · decide +kernel
  · intro P h
    simp only [Finset.mem_coe, knownEight, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [withInfinity, Set.ofPred, conductorFifteen]

theorem grantTen : knownTen.card = 10 ∧
    (knownTen : Set (Option (ℚ × ℚ))) ⊆ withInfinity grantCurve := by
  constructor
  · decide +kernel
  · intro P h
    simp only [Finset.mem_coe, knownTen, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [withInfinity, Set.ofPred, grantCurve]

def specialFiber (p : ℕ) [NeZero p] (f : ZMod p → ZMod p → ZMod p) :
    Finset (Option (ZMod p × ZMod p)) :=
  Finset.univ.filter fun P => (P.elim 0 fun z => f z.1 z.2) = 0

set_option maxHeartbeats 800000 in
theorem specialCounts :
    (specialFiber 2 conductorFifteen).card = 4 ∧ (specialFiber 7 grantCurve).card = 8 := by
  decide +kernel

theorem smallPrimeExcess :
    (specialFiber 2 conductorFifteen).card + (2*1-2) < knownEight.card ∧
    knownEight.card = (specialFiber 2 conductorFifteen).card + deltaBudget 2 4 0 := by
  rw [dyadicEight.1,specialCounts.1,deltaBudget_zeroOrder]
  decide

/-- This specialization still requires the actual logarithm and reduction data. -/
theorem dyadicCompleteness {w : ℕ}
    (C : ChabautyCharts 2 1 0 w (withInfinity (K := ℚ) conductorFifteen)
      ↥(specialFiber 2 conductorFifteen)) :
    withInfinity conductorFifteen = (knownEight : Set (Option (ℚ × ℚ))) := by
  obtain ⟨hfin,hb⟩ := stollBudget C (by decide)
  rw [Fintype.card_coe, specialCounts.1, Nat.mul_zero,deltaBudget_zeroOrder] at hb
  apply Eq.symm
  apply Set.eq_of_subset_of_ncard_le dyadicEight.2
  rw [Set.ncard_coe_finset,dyadicEight.1,← Nat.card_coe_set_eq]
  exact hb

local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem grantCompleteness {w : ℕ}
    (C : ChabautyCharts 7 2 1 w (withInfinity (K := ℚ) grantCurve)
      ↥(specialFiber 7 grantCurve)) :
    withInfinity grantCurve = (knownTen : Set (Option (ℚ × ℚ))) := by
  obtain ⟨hfin,hb⟩ := colemanBound C (by decide) (by decide)
  rw [Fintype.card_coe, specialCounts.2] at hb
  apply Eq.symm
  apply Set.eq_of_subset_of_ncard_le grantTen.2
  rw [Set.ncard_coe_finset,grantTen.1,← Nat.card_coe_set_eq]
  exact hb

#print axioms dyadicEight
#print axioms grantTen
#print axioms specialCounts
#print axioms smallPrimeExcess
#print axioms dyadicCompleteness
#print axioms grantCompleteness

end EffectiveMordellLangAndChabauty
