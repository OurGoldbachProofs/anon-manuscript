import GraphMatroidUltimateCore.PlaneConic

namespace GraphMatroidUltimate
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

/-- The entries of B, in row order. -/
abbrev PlaneMat (F : Type) := F × F × F × F

def planeAllowed (A B C : K) (g : PlaneMat K) : Prop :=
  let x := g.1
  let y := g.2.1
  let z := g.2.2.1
  let w := g.2.2.2
  A*y+B*(w-x)-C*z = 1 ∧ x*w-y*z ≠ 0 ∧ (x+1)*(w+1)-y*z ≠ 0

def planeB (A B C : K) : ℤ := Nat.card {g // planeAllowed A B C g}

def planeBad (A C x z w : K) := A*x*w-z*(1+C*z)=0

theorem planeGridSum (f : PlaneMat K → ℤ) :
    (∑ g, f g) = ∑ x, ∑ z, ∑ w, ∑ y, f (x,y,z,w) := by
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem planeEliminate (A C : K) (ha : A ≠ 0) (x z w : K) :
    (∑ y, planeI (planeAllowed A 0 C (x,y,z,w))) =
    1-planeI (planeBad A C x z w)-planeI (planeBad A C (x+1) z (w+1))+
    planeI (planeBad A C x z w ∧ planeBad A C (x+1) z (w+1)) := by
  let u := (1+C*z)/A
  have uniq (y : K) : A*y-C*z=1 ↔ y=u := by
    rw [sub_eq_iff_eq_add,show u=(1+C*z)/A from rfl,eq_div_iff ha,mul_comm]
  have eq (a b : K) : a*b-u*z=0 ↔ planeBad A C a z b := by
    unfold planeBad u
    rw [← mul_right_inj' ha, mul_zero]
    field_simp
  rw [Fintype.sum_eq_single u]
  · simp only [planeAllowed,zero_mul,add_zero,uniq,ne_eq,eq]
    by_cases hx : planeBad A C x z w <;> by_cases hy : planeBad A C (x+1) z (w+1) <;>
      simp [planeI,hx,hy]
  · intro y h
    simp [planeAllowed,planeI,uniq,h]

theorem planeBadSum (A C : K) (ha : A ≠ 0) :
    (∑ x, ∑ z, ∑ w, planeI (planeBad A C x z w)) = p^2+p*(1-planeI (C=0)) := by
  have row (x z : K) : (∑ w, planeI (planeBad A C x z w)) =
      1-planeI (x=0)+p*planeI (x=0)*planeI (z*(1+C*z)=0) := by
    unfold planeBad
    simp only [sub_eq_add_neg]
    rw [planeLin,mul_eq_zero,or_iff_right ha,neg_eq_zero]
    ring
  simp only [row,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,planeVertical,
    planeI_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem planeShiftSum (A C : K) :
    (∑ x, ∑ z, ∑ w, planeI (planeBad A C (x+1) z (w+1))) =
    ∑ x, ∑ z, ∑ w, planeI (planeBad A C x z w) := by
  have e (x z : K) : (∑ w, planeI (planeBad A C x z (w+1))) =
      ∑ w, planeI (planeBad A C x z w) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun w => planeI (planeBad A C x z w))
  simp only [e]
  exact Equiv.sum_comp (Equiv.addRight 1) (fun x => ∑ z, ∑ w, planeI (planeBad A C x z w))

theorem planeBoth (A C : K) (ha : A ≠ 0) (x z : K) :
    (∑ w, planeI (planeBad A C x z w ∧ planeBad A C (x+1) z (w+1))) =
    planeI (A*x*(x+1)+z*(1+C*z)=0) := by
  have eq (w : K) : (planeBad A C x z w ∧ planeBad A C (x+1) z (w+1)) ↔
      w = -(x+1) ∧ A*x*(x+1)+z*(1+C*z)=0 := by
    unfold planeBad
    constructor
    · rintro ⟨e,h⟩
      have E : w= -(x+1) := by
        rw [eq_neg_iff_add_eq_zero,← mul_right_inj' ha,mul_zero]
        linear_combination h-e
      subst w
      exact ⟨rfl,by linear_combination -e⟩
    · rintro ⟨rfl,h⟩
      constructor <;> linear_combination -h
  simp only [eq,planeI_and,← sum_mul,planeI_sum,one_mul]

def planeFormula (D : K) : ℤ :=
  p^3-2*((p:ℤ)^2+p*(1-planeI (D=0))) + p-planeE D+p*planeI (D= -1)

theorem planeDiagonal (A C : K) (ha : A ≠ 0) : planeB A 0 C = planeFormula (A*C) := by
  unfold planeB
  rw [planeI_card,planeGridSum]
  simp only [planeEliminate A C ha,sum_add_distrib,sum_sub_distrib]
  rw [planeShiftSum,planeBadSum A C ha]
  simp only [planeBoth A C ha,planeConic A C ha,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  unfold planeFormula
  rw [mul_eq_zero,or_iff_right ha]
  ring

end
end GraphMatroidUltimate
