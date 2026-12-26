import GraphMatroidUltimateCore.PlaneBasis

namespace GraphMatroidUltimate
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem planeTwoRoots (hp : 3 ≤ p) (B : K) (hb : B ≠ 0) : planeN (-(B^2)) = 2 := by
  have ne : B ≠ -B := by
    intro e
    have h : (2 : K)*B=0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e
    exact mul_ne_zero (GraphMatroidFrontier.twoUnit hp) hb h
  have eq (t : K) : planeI (t^2 = -(-(B^2))) = planeI (t=B) + planeI (t= -B) := by
    rw [neg_neg,sq_eq_sq_iff_eq_or_eq_neg]
    by_cases h : t=B <;> simp [planeI,h,ne]
  unfold planeN
  simp only [eq,sum_add_distrib,planeI_sum]
  norm_num

theorem planeSignMinusOne (hp : 3 ≤ p) : planeE (-1 : K) = 1 := by
  have h := planeTwoRoots hp (1 : K) one_ne_zero
  unfold planeE
  rw [one_pow] at h
  rw [h]
  norm_num

theorem planeSignZero : planeE (0 : K) = 0 := by rw [planeE,planeRootZero,sub_self]

theorem planeSignExact (hp : 3 ≤ p) (D : K) : planeE D ^ 2 = 1 - planeI (D=0) := by
  by_cases hd : D = 0
  · subst D
    simp [planeSignZero,planeI]
  simp [planeSignSquare hp D hd,planeI,hd]

theorem planeSignMoment (hp : 3 ≤ p) : ∑ D : K, planeE D ^ 2 = (p:ℤ)-1 := by
  simp only [planeSignExact hp,sum_sub_distrib,planeI_sum]
  simp [ZMod.card]

theorem planeSignCube (hp : 3 ≤ p) (D : K) : planeE D ^ 3 = planeE D := by
  by_cases hd : D = 0
  · simp [hd,planeSignZero]
  rw [show 3=2+1 by decide,pow_succ,planeSignSquare hp D hd,one_mul]

/-- Directions (1,t) and the vertical direction (0,1). -/
def planeLines (A B C : K) : ℤ :=
  planeI (C=0) + ∑ t : K, planeI (A+2*B*t+C*t^2=0)

theorem planeLineCount (hp : 3 ≤ p) (A B C : K) (h : (A,B,C) ≠ (0,0,0)) :
    planeLines A B C = planeN (A*C-B^2) := by
  unfold planeLines
  by_cases hc : C = 0
  · subst C
    by_cases hb : B = 0
    · subst B
      have ha : A ≠ 0 := fun e => h (by rw [e])
      rw [mul_zero A,zero_pow (by decide : 2 ≠ 0),sub_zero,planeRootZero]
      simp [planeI,ha]
    have two := mul_ne_zero (GraphMatroidFrontier.twoUnit hp) hb
    simp only [zero_mul,add_zero,mul_zero,zero_sub,planeTwoRoots hp B hb]
    simp_rw [add_comm A]
    rw [planeLin]
    simp [planeI,two]
  · have e (t : K) : A+2*B*t+C*t^2=0 ↔ (B+C*t)^2 = -(A*C-B^2) := by
      rw [← mul_right_inj' hc,mul_zero,eq_neg_iff_add_eq_zero]
      ring_nf
    rw [show planeI (C=0) = 0 by simp [planeI,hc],zero_add]
    simp only [e]
    exact Equiv.sum_comp ((Equiv.mulLeft₀ C hc).trans (Equiv.addLeft B))
      (fun t => planeI (t^2= -(A*C-B^2)))

end
end GraphMatroidUltimate
