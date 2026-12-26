import GraphMatroidUltimateCore.PlaneDiagonal

namespace GraphMatroidUltimate
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p

def planeConjugate (t : K) (g : PlaneMat K) : PlaneMat K :=
  let x := g.1
  let y := g.2.1
  let z := g.2.2.1
  let w := g.2.2.2
  (x-t*z, y+t*x-t*(w+t*z), z, w+t*z)

def planeShear (t : K) : PlaneMat K ≃ PlaneMat K where
  toFun := planeConjugate t
  invFun := planeConjugate (-t)
  left_inv g := by
    rcases g with ⟨x,y,z,w⟩
    simp [planeConjugate]
    ring
  right_inv g := by
    rcases g with ⟨x,y,z,w⟩
    simp [planeConjugate]
    ring

theorem planeShearCount (A B C t : K) :
    planeB A B C = planeB A (B+A*t) (C+2*B*t+A*t^2) := by
  unfold planeB
  congr 1
  apply Nat.card_congr
  apply (planeShear t).subtypeEquiv
  rintro ⟨x,y,z,w⟩
  simp only [planeAllowed,planeShear,Equiv.coe_fn_mk,planeConjugate]
  ring_nf

theorem planeSwapCount (A B C : K) :
    planeB A B C = planeB C (-B) A := by
  let r (g : PlaneMat K) := (g.2.2.2,-g.2.2.1,-g.2.1,g.1)
  have inv : Function.Involutive r := by rintro ⟨x,y,z,w⟩; simp [r]
  unfold planeB
  congr 1
  apply Nat.card_congr
  apply (show PlaneMat K ≃ PlaneMat K from ⟨r,r,inv,inv⟩).subtypeEquiv
  rintro ⟨x,y,z,w⟩
  change planeAllowed A B C (x,y,z,w) ↔ planeAllowed C (-B) A (w,-z,-y,x)
  simp only [planeAllowed]
  ring_nf

theorem planeFirst (A B C : K) (ha : A ≠ 0) :
    planeB A B C = planeFormula (A*C-B^2) := by
  rw [planeShearCount A B C (-B/A)]
  rw [show B+A*(-B/A)=0 by field_simp; ring,planeDiagonal _ _ ha]
  congr 1
  field_simp
  ring

theorem planeSecond (A B C : K) (hc : C ≠ 0) :
    planeB A B C = planeFormula (A*C-B^2) := by
  rw [planeSwapCount,planeFirst _ _ _ hc]
  congr 1
  ring

theorem planeCount (hp : 3 ≤ p) (A B C : K) (h : (A,B,C) ≠ (0,0,0)) :
    planeB A B C = planeFormula (A*C-B^2) := by
  by_cases ha : A = 0
  · subst A
    by_cases hc : C = 0
    · subst C
      have hb : B ≠ 0 := fun e => h (by rw [e])
      rw [planeShearCount _ _ _ 1,planeSecond]
      · congr 1
        ring
      · simpa using mul_ne_zero (GraphMatroidFrontier.twoUnit hp) hb
    exact planeSecond _ _ _ hc
  exact planeFirst _ _ _ ha

theorem planeZeroCount : planeB (0 : K) 0 0 = 0 := by
  unfold planeB
  rw [planeI_card]
  simp [planeI,planeAllowed]

theorem planeRankOne : planeFormula (0 : K) = p^2*((p:ℤ)-2)+p := by
  unfold planeFormula planeE
  rw [planeRootZero]
  simp [planeI]
  ring

theorem planeRegular (D : K) (hd : D ≠ 0) :
    planeFormula D = p^3-2*((p:ℤ)^2+p)+p-planeE D+p*planeI (D= -1) := by
  unfold planeFormula
  rw [show planeI (D=0) = 0 by simp [planeI,hd]]
  ring

theorem planeBResidue (hp : 3 ≤ p) (A B C : K) (hd : A*C-B^2 ≠ 0) :
    (p:ℤ) ∣ planeB A B C + planeE (A*C-B^2) := by
  have ne : (A,B,C) ≠ (0,0,0) := by
    rintro e
    simp only [Prod.mk.injEq] at e
    simp [e.1,e.2.1,e.2.2] at hd
  rw [planeCount hp A B C ne,planeRegular _ hd]
  refine ⟨(p:ℤ)^2-2*p-1+planeI (A*C-B^2= -1),?_⟩
  ring

end
end GraphMatroidUltimate
