import GraphMatroidUltimateCore.PlaneQuadrics

namespace GraphMatroidUltimate
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem planeVertical (C : K) :
    (∑ z : K, planeI (z*(1+C*z)=0)) = 2 - planeI (C=0) := by
  have e (z : K) : planeI (z*(1+C*z)=0) = planeI (z=0) + planeI (C*z+1=0) := by
    by_cases hz : z=0
    · simp [planeI,hz]
    · simp [planeI,hz,add_comm]
  simp only [e,sum_add_distrib,planeI_sum,planeLin]
  rw [show planeI ((1 : K) = 0) = 0 by simp [planeI]]
  ring

theorem planeIsotropic (A C : K) (ha : A ≠ 0) :
    (∑ t : K, planeI (A+C*t^2=0)) = planeN (A*C) - planeI (C=0) := by
  by_cases hc : C = 0
  · subst C
    rw [mul_zero,planeRootZero]
    simp [planeI,ha]
  · have eq (t : K) : A+C*t^2=0 ↔ (C*t)^2 = -(A*C) := by
      rw [← mul_right_inj' hc, mul_zero,eq_neg_iff_add_eq_zero]
      ring_nf
    unfold planeN
    rw [show planeI (C=0) = 0 by simp [planeI,hc],sub_zero]
    simp only [eq]
    exact Equiv.sum_comp (Equiv.mulLeft₀ C hc) (fun t => planeI (t^2= -(A*C)))

theorem planeSlice (A C x : K) :
    (∑ z : K, planeI (A*x*(x+1)+z*(1+C*z)=0)) =
      planeI (x=0) * (2-planeI (C=0)) +
      ∑ t : K, (planeI ((A+C*t^2)*x+(A+t)=0) - planeI (x=0) * planeI (t= -A)) := by
  by_cases hx : x = 0
  · subst x
    have eq (t : K) : A+t=0 ↔ t= -A := by rw [add_comm,← eq_neg_iff_add_eq_zero]
    simp only [mul_zero,zero_mul,zero_add,planeVertical,eq]
    rw [show planeI True = 1 by simp [planeI]]
    simp
  · rw [show planeI (x=0) = 0 by simp [planeI,hx]]
    simp only [zero_mul,sub_zero,zero_add]
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ x hx)
      (fun z => planeI (A*x*(x+1)+z*(1+C*z)=0))]
    apply sum_congr rfl
    intro t _
    change planeI (A*x*(x+1)+x*t*(1+C*(x*t))=0) = _
    rw [show A*x*(x+1)+x*t*(1+C*(x*t))=x*((A+C*t^2)*x+(A+t)) by ring,
      mul_eq_zero,or_iff_right hx]

theorem planeSlopeSum (A C t : K) :
    (∑ x : K, (planeI ((A+C*t^2)*x+(A+t)=0) - planeI (x=0) * planeI (t= -A))) =
    1 - planeI (A+C*t^2=0) + planeI (t= -A) * (p*planeI (A+C*t^2=0)) - planeI (t= -A) := by
  rw [sum_sub_distrib,planeLin,← sum_mul,planeI_sum,add_comm A t,show t+A=0 ↔ t= -A from eq_neg_iff_add_eq_zero.symm]
  ring

theorem planeConic (A C : K) (ha : A ≠ 0) :
    (∑ x : K, ∑ z : K, planeI (A*x*(x+1)+z*(1+C*z)=0)) =
      p - planeE (A*C) + p*planeI (A*C= -1) := by
  have eq : A+C*(-A)^2=0 ↔ A*C= -1 := by
    rw [show A+C*(-A)^2=A*(A*C+1) by ring,mul_eq_zero,or_iff_right ha,
      ← eq_neg_iff_add_eq_zero]
  simp only [planeSlice,sum_add_distrib]
  rw [← sum_mul,planeI_sum,sum_comm]
  simp only [planeSlopeSum]
  simp only [sum_sub_distrib,sum_add_distrib,planeI_single,eq,planeI_sum,
    planeIsotropic A C ha,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  unfold planeE
  ring

end
end GraphMatroidUltimate
