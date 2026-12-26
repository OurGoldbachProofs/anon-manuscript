import CondensedApex.LowerPerturb

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedApex.Lower
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price hiding mass
open Finset Matrix

/-- The extraction argument depends only on a lower bound on the total mass,
a rank-three separation and the estimate for four approximate atoms. -/
theorem extension {Z : Mat} {s b : ℝ}
    (hm : 371/10 ≤ mass Z)
    (hsep : ∀ x y : I → Vec, x 3 = 0 → 4 ≤ mass (Z - ∑ i, vecMulVec (x i) (y i)))
    (hrep : ∀ x y : I → Vec, ∀ E, (∑ i, vecMulVec (x i) (y i)) = Z-E → mass E < 4 →
      root (1-mass E/4)*cutoff ≤ ∑ i, root (mass (vecMulVec (x i) (y i))))
    (h : Rep Z s b) : cutoff ≤ s := by
  by_contra! hb
  obtain ⟨u,v,p,_,_,hp,h⟩ := extract h
  obtain ⟨a,b',q,_,h₁,hq,h⟩ := extract h
  obtain ⟨d,e,r,_,h₂,hr,h⟩ := extract h
  obtain ⟨g',l,x,hx,h₃,hx',h⟩ := extract h
  let A := vecMulVec u v
  let B := vecMulVec a b'
  let D := vecMulVec d e
  let F := vecMulVec g' l
  let t := s-p-q-r-x
  let E := Z-A-B-D-F
  change Rep E t x at h
  obtain ⟨ht,hv,hc⟩ := rep_estimate h
  change mass A ≤ _ at hp
  change mass B ≤ _ at hq
  change mass D ≤ _ at hr
  change mass F ≤ _ at hx'
  have sep : 4 ≤ x^3+mass E := by
    have h₄ := hsep ![u,a,d,0] ![v,b',e,0] rfl
    rw [Fin.sum_univ_four] at h₄
    change 4 ≤ mass (Z-(A+B+D+vecMulVec (0:Vec) (0:Vec))) at h₄
    rw [show vecMulVec (0:Vec) (0:Vec) = (0:Mat) by ext; simp,
      show Z-(A+B+D+0) = Z-A-B-D by abel] at h₄
    unfold E
    linarith only [h₄,hx',residual_mass (Z-A-B-D) F]
  have budget : p+q+r+x+t ≤ ceiling := by
    unfold t ceiling
    unfold cutoff at hb
    linarith only [hb]
  have small : t < 1/2 := by
    apply tail_window hx (by linarith only [budget,h₁,h₂,h₃]) hv hc sep
    have bound := packed_cubes (t := t+target-ceiling) hx h₁ h₂ h₃
      (by linarith only [budget])
    rw [show target-3*x-(t+target-ceiling) = ceiling-3*x-t by ring] at bound
    unfold E
    linarith only [bound,hm,residual_mass Z A,residual_mass (Z-A) B,
      residual_mass (Z-A-B) D,residual_mass (Z-A-B-D) F,hp,hq,hr,hx']
  have repair₄ := hrep ![u,a,d,g'] ![v,b',e,l] E (by
    rw [Fin.sum_univ_four]
    change A+B+D+F = _
    unfold E
    abel) (by linarith only [hc,pow_le_pow_left₀ ht small.le 3])
  rw [Fin.sum_univ_four] at repair₄
  have hh : cutoff-t ≤ p+q+r+x := ((absorb_charge ht small hc).trans repair₄).trans
    (add_le_add (add_le_add (add_le_add (component hp) (component hq)) (component hr))
      (component hx'))
  unfold t at hh
  linarith only [hb,hh]

theorem series_bound {s b : ℝ} (h : Rep M s b) : cutoff ≤ s := by
  apply extension _ _ (fun _ _ _ => repaired) h
  · have ht (i j : I) : |M i j| = W i*W j := by
      rw [M,of_apply,abs_mul,abs_mul,absH,abs_of_pos (Wpos i),abs_of_pos (Wpos j),mul_one]
    simp only [mass,ht,Fin.sum_univ_four]
    norm_num [W,headRoot]
  · intro x y hz
    apply le_trans _ (down_le _)
    apply rank_three (fun i => back (x i)) (fun i => back (y i))
    · funext i; simp [hz,back]
    exact descend (by rw [sub_sub_cancel])

end CondensedApex.Lower
