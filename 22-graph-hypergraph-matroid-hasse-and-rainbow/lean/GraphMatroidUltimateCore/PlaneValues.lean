import GraphMatroidUltimateCore.PlaneDirections

namespace GraphMatroidUltimate
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

theorem planeQuadratic (hp : 3 ≤ p) (a : K) :
    (∑ x : K, planeI (x^2=a)) = quadraticChar K a + 1 := by
  have hc : ringChar K ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [← planeI_card,Nat.card_eq_fintype_card,← quadraticChar_card_sqrts hc,Set.toFinset_card]
  rfl

theorem planeLegendre (hp : 3 ≤ p) (D : K) : planeE D = quadraticChar K (-D) := by
  rw [planeE,planeN,planeQuadratic hp,add_sub_cancel_right]

theorem planeHyperbola (hp : 3 ≤ p) (a : K) :
    (∑ y : K, quadraticChar K (y^2-a)) = -1 + p*planeI (a=0) := by
  have hn := GraphMatroidFrontier.twoUnit hp
  have e (y : K) : quadraticChar K (y^2-a) =
      (∑ x : K, planeI (2*x*y+(x^2+a)=0))-1 := by
    rw [eq_sub_iff_add_eq,← planeQuadratic hp]
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => planeI (x^2=y^2-a))]
    apply sum_congr rfl
    intro x _
    change planeI ((x+y)^2=y^2-a) = _
    rw [← sub_eq_zero (a:=(x+y)^2) (b:=y^2-a)]
    ring_nf
  have h (x : K) : (∑ y, planeI (2*x*y+(x^2+a)=0)) =
      1-planeI (x=0)+planeI (x=0)*(p*planeI (x^2+a=0)) := by
    rw [planeLin,mul_eq_zero,or_iff_right hn]
    ring
  simp only [e]
  rw [sum_sub_distrib,sum_comm]
  simp only [h,sum_add_distrib,sum_sub_distrib,planeI_sum,planeI_single,zero_pow
    (by decide : 2 ≠ 0),zero_add]
  ring

def planeValue (A B C x y : K) := A*x^2+2*B*x*y+C*y^2

theorem planeValueFirst (hp : 3 ≤ p) (A B C t : K) (ha : A ≠ 0) (hd : A*C-B^2 ≠ 0) :
    (∑ y, ∑ x, planeI (planeValue A B C x y=t)) =
      p-planeE (A*C-B^2)+p*planeE (A*C-B^2)*planeI (t=0) := by
  let D := A*C-B^2
  let a := A*t/D
  have eq (x y : K) : planeValue A B C x y=t ↔ (A*x+B*y)^2= -D*(y^2-a) := by
    have he : D*a=A*t := mul_div_cancel₀ _ hd
    rw [← mul_right_inj' ha,← sub_eq_zero (a:=A*planeValue A B C x y),
      ← sub_eq_zero (a:=(A*x+B*y)^2)]
    have r : A*planeValue A B C x y-A*t = (A*x+B*y)^2- -D*(y^2-a) := by
      rw [neg_mul,mul_sub D,he]
      unfold planeValue D
      ring
    rw [r]
  have h (y : K) : (∑ x, planeI (planeValue A B C x y=t)) =
      planeE D*quadraticChar K (y^2-a)+1 := by
    simp only [eq]
    rw [planeLegendre hp,← map_mul,← planeQuadratic hp]
    exact Equiv.sum_comp ((Equiv.mulLeft₀ A ha).trans (Equiv.addRight (B*y)))
      (fun x => planeI (x^2= -D*(y^2-a)))
  have zero : a=0 ↔ t=0 := by
    change A*t/D=0 ↔ _
    rw [div_eq_zero_iff,mul_eq_zero,or_iff_right ha,or_iff_left hd]
  simp only [h,sum_add_distrib,← mul_sum,planeHyperbola hp,zero,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]
  unfold D
  ring

theorem planeValueCount (hp : 3 ≤ p) (A B C t : K) (hd : A*C-B^2 ≠ 0) :
    (∑ y, ∑ x, planeI (planeValue A B C x y=t)) =
      p-planeE (A*C-B^2)+p*planeE (A*C-B^2)*planeI (t=0) := by
  by_cases ha : A=0
  · subst A
    have hb : B ≠ 0 := fun e => hd (by simp [e])
    have hn := mul_ne_zero (GraphMatroidFrontier.twoUnit hp) hb
    have h (y : K) : (∑ x, planeI (planeValue 0 B C x y=t)) =
        1-planeI (y=0)+planeI (y=0)*(p*planeI (C*y^2-t=0)) := by
      have eq (x : K) : planeValue 0 B C x y=t ↔ 2*B*y*x+(C*y^2-t)=0 := by
        rw [← sub_eq_zero (a:=planeValue 0 B C x y)]
        unfold planeValue
        ring_nf
      simp only [eq]
      rw [planeLin,mul_eq_zero,or_iff_right hn]
      ring
    simp only [h,sum_add_distrib,sum_sub_distrib,planeI_sum,planeI_single,zero_mul,zero_sub,
      zero_pow (by decide : 2 ≠ 0),mul_zero,neg_eq_zero,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,planeE,planeTwoRoots hp B hb]
    ring
  exact planeValueFirst hp _ _ _ _ ha hd

end
end GraphMatroidUltimate
