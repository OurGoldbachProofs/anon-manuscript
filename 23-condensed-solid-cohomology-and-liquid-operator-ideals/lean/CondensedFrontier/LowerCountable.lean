import CondensedFrontier.LowerSeries
import CondensedFrontier.LowerRepair
import CondensedFrontier.LowerTail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

open Matrix

lemma packed_cubes {p q r x t : ℝ} (hx : 0 ≤ x) (h₁ : q ≤ p) (h₂ : r ≤ q)
    (h₃ : x ≤ r) (h : p+q+r+x+t ≤ target) :
    p^3+q^3+r^3 ≤ (target-3*x-t)^3+2*x^3 := by
  have ha := shift_cube hx (h₃.trans h₂) h₁ (show x+(p+q-x) = q+p by ring)
  have hb := shift_cube hx h₃ (show r ≤ p+q-x by linarith only [h₁,h₂,h₃])
    (show x+(p+q+r-2*x) = r+(p+q-x) by ring)
  have hc := pow_le_pow_left₀ (show 0 ≤ p+q+r-2*x by linarith only [hx,h₁,h₂,h₃])
    (show p+q+r-2*x ≤ target-3*x-t by linarith only [h]) 3
  linarith only [ha,hb,hc]

lemma component {u v : Vec} {a : ℝ} (h : mass (vecMulVec u v) ≤ a^3) :
    root (mass (vecMulVec u v)) ≤ a :=
  (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp ((root_cube (mass_nn _)).le.trans h)

/-- No hypothesis on the number of rank-one terms. -/
theorem countable {s b : ℝ} (h : Rep C s b) : target ≤ s := by
  by_contra! hbad
  obtain ⟨u,v,p,_,_,hp,m⟩ := extract h
  obtain ⟨u₁,v₁,q,_,h₁,hq,m⟩ := extract m
  obtain ⟨u₂,v₂,r,_,h₂,hr,m⟩ := extract m
  obtain ⟨u₃,v₃,x,hx,h₃,hx',m⟩ := extract m
  let A := vecMulVec u v
  let B := vecMulVec u₁ v₁
  let D := vecMulVec u₂ v₂
  let Z := vecMulVec u₃ v₃
  let E := C-A-B-D-Z
  let t := s-p-q-r-x
  change Rep E t x at m
  obtain ⟨ht,hv,hc⟩ := rep_estimate m
  have h4 : 4 ≤ x^3+mass E := by
    have he : (∑ i : I, vecMulVec (![u,u₁,u₂,(0:Vec)] i) (![v,v₁,v₂,(0:Vec)] i)) =
        C-(C-A-B-D) := by
      rw [Fin.sum_univ_four]
      change A+B+D+vecMulVec (0:Vec) (0:Vec) = _
      rw [show vecMulVec (0:Vec) (0:Vec) = (0:Mat) by ext; simp]
      abel
    have ha := rank_three _ _ rfl _ he
    change mass Z ≤ _ at hx'
    unfold E
    linarith only [ha,hx',residual_mass (C-A-B-D) Z]
  have hf : p+q+r+x+t ≤ target := by unfold t; linarith only [hbad]
  have ht' : t < 1/2 := by
    apply tiny_tail hx (by linarith only [h₁,h₂,h₃,hf]) hv hc h4
    have ha := packed_cubes hx h₁ h₂ h₃ hf
    rw [← mass_C]
    change mass A ≤ _ at hp
    change mass B ≤ _ at hq
    change mass D ≤ _ at hr
    change mass Z ≤ _ at hx'
    unfold E
    linarith only [ha,hp,hq,hr,hx',residual_mass C A,residual_mass (C-A) B,
      residual_mass (C-A-B) D,residual_mass (C-A-B-D) Z]
  have he : (∑ i : I, vecMulVec (![u,u₁,u₂,u₃] i) (![v,v₁,v₂,v₃] i)) = C-E := by
    rw [Fin.sum_univ_four]
    change A+B+D+Z = _
    unfold E
    abel
  have hsmall : mass E < 4 := by linarith only [hc,pow_le_pow_left₀ ht ht'.le 3]
  have hall := (absorb ht ht' hc).trans (repair_price he hsmall)
  rw [Fin.sum_univ_four] at hall
  change target-t ≤ root (mass A)+root (mass B)+root (mass D)+root (mass Z) at hall
  have hl : target-t ≤ p+q+r+x := hall.trans
    (add_le_add (add_le_add (add_le_add (component hp) (component hq)) (component hr))
      (component hx'))
  unfold t at hl
  linarith only [hl,hbad]

end CondensedFrontier.Lower
