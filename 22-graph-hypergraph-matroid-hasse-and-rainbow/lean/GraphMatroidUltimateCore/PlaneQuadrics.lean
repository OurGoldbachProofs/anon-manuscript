import Mathlib
import GraphMatroidFrontierCore.OddOrder

namespace GraphMatroidUltimate
open Finset
open scoped Classical
noncomputable section

def planeI (P : Prop) : ℤ := if P then 1 else 0

theorem planeI_card {X : Type*} [Fintype X] (P : X → Prop) :
    (Nat.card {x // P x} : ℤ) = ∑ x, planeI (P x) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole]
  rfl

theorem planeI_sum {X : Type*} [Fintype X] (a : X) : ∑ x, planeI (x = a) = 1 := by
  rw [← planeI_card]
  simp

theorem planeI_and (P Q : Prop) : planeI (P ∧ Q) = planeI P * planeI Q := by
  by_cases h : P <;> simp [planeI,h]

theorem planeI_single {X : Type*} [Fintype X] (a : X) (f : X → ℤ) :
    (∑ x, planeI (x = a) * f x) = f a := by
  rw [Fintype.sum_eq_single a]
  · simp [planeI]
  · intro x h
    simp [planeI,h]

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem planeLin (a b : K) :
    (∑ x : K, planeI (a*x+b = 0)) = 1 - planeI (a=0) + p*planeI (a=0)*planeI (b=0) := by
  by_cases ha : a = 0
  · simp [ha,planeI,ZMod.card]
  · have e (x : K) : a*x+b=0 ↔ x=(-b)/a := by
      rw [eq_div_iff ha,mul_comm,eq_neg_iff_add_eq_zero]
    simp only [e,planeI_sum]
    simp [planeI,ha]

def planeN (D : K) := ∑ y : K, planeI (y^2 = -D)
def planeE (D : K) := planeN D - 1

theorem planeRootTotal :
    (∑ D : K, planeN D) = p := by
  unfold planeN
  rw [sum_comm]
  have e (x D : K) : x^2 = -D ↔ D = -(x^2) := by rw [eq_comm,neg_eq_iff_eq_neg]
  simp only [e,planeI_sum]
  simp [ZMod.card]

theorem planeSignTotal : (∑ D : K, planeE D) = 0 := by
  simp [planeE,sum_sub_distrib,planeRootTotal,ZMod.card]

theorem planeRootZero : planeN (0 : K) = 1 := by
  unfold planeN
  simp only [neg_zero,sq_eq_zero_iff,planeI_sum]

theorem planeSignSquare (hp : 3 ≤ p) (D : K) (hd : D ≠ 0) : planeE D ^ 2 = 1 := by
  unfold planeE planeN
  by_cases h : ∃ x : K, x^2 = -D
  · obtain ⟨x,hx⟩ := h
    have ne : x ≠ -x := by
      intro e
      have hz : (2:K)*x=0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e
      have eq := (mul_eq_zero.mp hz).resolve_left (GraphMatroidFrontier.twoUnit hp)
      simp [eq,hd] at hx
    have rel (y : K) : planeI (y^2 = -D) = planeI (y=x)+planeI (y= -x) := by
      rw [← hx,sq_eq_sq_iff_eq_or_eq_neg]
      by_cases e : y=x
      · simp [e,ne,planeI]
      · simp [e,planeI]
    simp only [rel,sum_add_distrib,planeI_sum]
    norm_num
  · push Not at h
    simp [planeI,h]

def planeQ (D : K) := {q : K × K × K // q.1*q.2.2-q.2.1^2=D}

theorem planeQCount (D : K) :
    (Nat.card (planeQ D) : ℤ) = p*(p+planeE D) := by
  have line (a y : K) :
      (∑ c : K, planeI (a*c-y^2=D)) =
        1-planeI (a=0) + p*planeI (a=0)*planeI (y^2= -D) := by
    have eq (c : K) : a*c-y^2=D ↔ a*c+(-(y^2)-D)=0 := by
      rw [← sub_eq_zero (a:=a*c-y^2) (b:=D)]
      ring_nf
    simp only [eq]
    rw [planeLin,sub_eq_zero,neg_eq_iff_eq_neg]
  unfold planeQ
  rw [planeI_card,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,line,sum_add_distrib,sum_sub_distrib,← mul_sum,
    ← sum_mul,sum_const,card_univ,ZMod.card,nsmul_eq_mul,planeI_sum]
  unfold planeE planeN
  ring

end
end GraphMatroidUltimate
