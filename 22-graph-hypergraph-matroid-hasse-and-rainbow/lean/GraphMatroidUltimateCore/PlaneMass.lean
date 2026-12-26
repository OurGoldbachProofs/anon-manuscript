import GraphMatroidUltimateCore.PlaneDirections

namespace GraphMatroidUltimate
open Finset
noncomputable section

abbrev PlaneForm (F : Type) := F × F × F

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def planeDet (q : PlaneForm K) := q.1*q.2.2-q.2.1^2
def planeMass (D : K) := (Nat.card (planeQ D) : ℤ) * planeFormula D
def planeCore (n : ℕ) := (n:ℤ)^3-2*(n:ℤ)^2-n

theorem planeWeightedSum (hp : 3 ≤ p) (w : K → ℤ) :
    (∑ q : PlaneForm K, w (planeDet q) * planeB q.1 q.2.1 q.2.2) =
      (∑ D : K, w D * planeMass D) - w 0 * planeFormula (0 : K) := by
  have h (q : PlaneForm K) :
      w (planeDet q) * planeB q.1 q.2.1 q.2.2 =
      w (planeDet q) * planeFormula (planeDet q) - planeI (q=(0,0,0))*(w 0 * planeFormula (0 : K)) := by
    rcases q with ⟨A,B,C⟩
    by_cases e : (A,B,C)=(0,0,0)
    · obtain ⟨rfl,rfl,rfl⟩ : A=0 ∧ B=0 ∧ C=0 := by simpa using e
      simp [planeDet,planeI,planeZeroCount]
    · rw [show planeI ((A,B,C)=(0,0,0))=0 by simp [planeI,e],zero_mul,sub_zero]
      exact congrArg (w (planeDet (A,B,C)) * ·) (planeCount hp _ _ _ e)
  simp only [h,sum_sub_distrib,← sum_mul,planeI_sum,one_mul]
  congr 1
  rw [← Fintype.sum_fiberwise' planeDet (fun D : K => w D * planeFormula D)]
  apply sum_congr rfl
  intro D _
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul]
  change (Nat.card (planeQ D) : ℤ)*(w D*planeFormula D) = _
  unfold planeMass
  ring

theorem planeMassExpand (hp : 3 ≤ p) (D : K) :
    planeMass D = (p:ℤ)^2*planeCore p + p*(planeCore p-p)*planeE D -
      p*planeE D^2 + 2*(p:ℤ)^3*planeI (D=0) + (p:ℤ)^2*(p+1)*planeI (D= -1) := by
  unfold planeMass planeCore
  rw [planeQCount]
  by_cases hd : D = 0
  · subst D
    rw [planeRankOne,planeSignZero]
    simp [planeI]
    ring
  rw [planeRegular D hd,show planeI (D=0)=0 by simp [planeI,hd]]
  by_cases he : D = -1
  · subst D
    rw [planeSignMinusOne hp]
    ring
  rw [show planeI (D= -1)=0 by simp [planeI,he]]
  ring

theorem planeMassSignExpand (hp : 3 ≤ p) (D : K) :
    planeE D * planeMass D = (p:ℤ)^2*planeCore p*planeE D +
      p*(planeCore p-p)*planeE D^2-p*planeE D + (p:ℤ)^2*(p+1)*planeI (D= -1) := by
  rw [planeMassExpand hp]
  by_cases h : D=0
  · subst D
    simp [planeI,planeSignZero]
  rw [show planeI (D=0)=0 by simp [planeI,h]]
  by_cases he : D= -1
  · subst D
    rw [planeSignMinusOne hp]
    ring
  rw [show planeI (D= -1)=0 by simp [planeI,he]]
  linear_combination -(p:ℤ) * planeSignCube hp D

theorem planeMassTotal (hp : 3 ≤ p) :
    (∑ D : K, planeMass D) - planeFormula (0 : K) =
      (p:ℤ)^2 * ((p:ℤ)^4-2*(p:ℤ)^3-(p:ℤ)^2+2*p+2) := by
  simp only [planeMassExpand hp,sum_add_distrib,sum_sub_distrib,← mul_sum,
    planeSignTotal,planeSignMoment hp,planeI_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [planeRankOne]
  unfold planeCore
  ring

theorem planeMassSigned (hp : 3 ≤ p) :
    (∑ D : K, planeE D * planeMass D) = (p:ℤ)^2 * ((p:ℤ)^3-3*(p:ℤ)^2+p+3) := by
  simp only [planeMassSignExpand hp,sum_add_distrib,sum_sub_distrib,← mul_sum,
    planeSignTotal,planeSignMoment hp,planeI_sum]
  unfold planeCore
  ring

end
end GraphMatroidUltimate
