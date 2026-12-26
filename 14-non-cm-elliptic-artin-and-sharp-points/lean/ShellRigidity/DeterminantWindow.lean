import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace DeterminantWindow
open Finset

open Real

noncomputable def excess (x : ℝ) : ℝ := log (1+x) - x + x^2/2 - x^3/3 + 3*x^4/8

theorem slope (x : ℝ) (hx : -(3/10) ≤ x) :
    HasDerivAt excess (x^3*(1+3*x)/(2*(1+x))) x := by
  have hp : 0 < 1+x := by linarith
  have a := hasDerivAt_id' x
  have b := (a.const_add (1:ℝ)).log hp.ne'
  have c := (((b.sub a).add ((a.pow 2).div_const 2)).sub
      ((a.pow 3).div_const 3)).add (((a.pow 4).const_mul 3).div_const 8)
  convert c using 1 <;> try rfl
  norm_num
  field_simp
  ring

theorem logLower (x : ℝ) (hx : -(3/10) ≤ x) :
    -log (1+x) ≤ -x + x^2/2 - x^3/3 + 3*x^4/8 := by
  have hf : DifferentiableOn ℝ excess (Set.Ici (-(3/10))) :=
    fun y hy => (slope y hy).differentiableAt.differentiableWithinAt
  have hz : excess 0 = 0 := by norm_num [excess]
  suffices 0 ≤ excess x by unfold excess at this; linarith
  rcases le_total x 0 with h|h
  · have hl := hf.mono (show Set.Icc (-(3/10):ℝ) 0 ⊆ Set.Ici (-(3/10)) from Set.Icc_subset_Ici_self)
    have hm : AntitoneOn excess (Set.Icc (-(3/10)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hl.continuousOn
        (hl.mono interior_subset) ?_
      intro y hy
      obtain ⟨a,b⟩ := (show y ∈ Set.Icc (-(3/10):ℝ) 0 from interior_subset hy)
      rw [(slope y a).deriv]
      have hy3 : y^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) b]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hy3 (by linarith)) (by linarith)
    rw [← hz]
    exact hm ⟨hx,h⟩ ⟨by norm_num,le_rfl⟩ h
  · have hl := hf.mono (Set.Ici_subset_Ici.mpr (show -(3/10:ℝ) ≤ 0 by norm_num))
    have hm : MonotoneOn excess (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) hl.continuousOn
        (hl.mono interior_subset) ?_
      intro y hy
      have hy0 : 0 ≤ y := interior_subset hy
      rw [(slope y (by linarith)).deriv]
      positivity
    rw [← hz]
    exact hm (show (0:ℝ) ≤ 0 by norm_num) h h

theorem smallExp (x : ℝ) (h : 0 ≤ x) (hs : x ≤ 1/2) :
    exp x ≤ 1+x+2*x^2/3 := by
  let f := fun y : ℝ => log (1+y+2*y^2/3) - y
  have hf (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
      HasDerivAt f ((1+4*y/3)/(1+y+2*y^2/3)-1) y := by
    have h0 := hy.1
    have hp : 0 < 1+y+2*y^2/3 := by positivity
    have a := hasDerivAt_id' y
    have b := ((a.const_add (1:ℝ)).add (((a.pow 2).const_mul 2).div_const 3)).log hp.ne'
    convert b.sub a using 1
    simp only [Pi.pow_apply,Pi.add_apply]
    ring
  have hd : DifferentiableOn ℝ f (Set.Icc 0 (1/2)) :=
    fun y hy => (hf y hy).differentiableAt.differentiableWithinAt
  have hm : MonotoneOn f (Set.Icc 0 (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuousOn
      (hd.mono interior_subset) ?_
    intro y hy
    have hu : y ∈ Set.Icc (0:ℝ) (1/2) := interior_subset hy
    rw [(hf y hu).deriv,sub_nonneg]
    obtain ⟨a,b⟩ := hu
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ht := hm (show (0:ℝ) ∈ Set.Icc 0 (1/2) by constructor <;> norm_num) ⟨h,hs⟩ h
  rw [← le_log_iff_exp_le (by positivity)]
  norm_num [f] at ht
  linarith

theorem determinant (r t z : ℝ) (hr : 0 ≤ r) (hd : r ≤ 21/200)
    (ht : |t| ≤ 3*r/10) (hz : z ≤ r/3-2*t/9+5*r^2/24) :
    exp z ≤ 1+r/3-2*t/9+r^2/3 := by
  let w := r/3-2*t/9+5*r^2/24
  obtain ⟨hu,hv⟩ := abs_le.mp ht
  have hw : 0 ≤ w := by unfold w; nlinarith
  have hb : w ≤ 17*r/40 := by unfold w; nlinarith
  have he := smallExp w hw (by linarith)
  have hs := pow_le_pow_left₀ hw hb 2
  apply (exp_le_exp.mpr hz).trans
  change exp w ≤ _
  apply he.trans
  unfold w at *
  linarith only [hs,sq_nonneg r]

theorem logSum {ι : Type} (s : Finset ι) (x : ι → ℝ) (r t : ℝ)
    (hx : ∀ i ∈ s, -(3/10) ≤ x i) (hz : ∑ i ∈ s, x i = 0)
    (hr : ∑ i ∈ s, x i^2 = r) (ht : ∑ i ∈ s, x i^3 = t)
    (hu : ∀ i ∈ s, x i^2 ≤ 5*r/6) :
    (2/3)*∑ i ∈ s, -log (1+x i) ≤ r/3-2*t/9+5*r^2/24 := by
  have h : ∑ i ∈ s, -log (1+x i) ≤
      ∑ i ∈ s, (-x i + (x i)^2/2 - (x i)^3/3 + (5*r/16)*(x i)^2) := by
    apply sum_le_sum
    intro i hi
    linarith only [logLower _ (hx i hi),
      mul_le_mul_of_nonneg_right (hu i hi) (sq_nonneg (x i))]
  simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← sum_div,
    ← mul_sum,hz,hr,ht] at h
  rw [sum_neg_distrib]
  linarith only [h]

end DeterminantWindow

#print axioms DeterminantWindow.slope
#print axioms DeterminantWindow.logLower
#print axioms DeterminantWindow.smallExp
#print axioms DeterminantWindow.determinant
#print axioms DeterminantWindow.logSum
