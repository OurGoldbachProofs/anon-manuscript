import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace E7Stability
open Real Finset

-- Four distinct outer lines and their common sum. Units are 100 times the Gaussian scale.
theorem fork (a b c d e : ℝ)
    (h : (a-569)^2+(b-569)^2+(c-569)^2+(d-569)^2+(e-569)^2 ≤ 5000)
    (hd : 2*940 ≤ a+b+d+e-c) : False := by
  have g : 173 ≤ (a-569)+(b-569)-(c-569)+(d-569)+(e-569) := by linarith
  linarith only [h,g,sq_nonneg (a-569-34),sq_nonneg (b-569-34),sq_nonneg (c-569+34),
    sq_nonneg (d-569-34),sq_nonneg (e-569-34)]

theorem trace (c g : ℝ) (hc : c ≤ 1368) (hw : 63^2 ≤ 7*g)
    (ht : g ≤ 63 + c*82/300 + ((63*62-c)*198^2 + 4*198*62*562 + 248*5000)/1060^2) :
    False := by
  linarith

theorem variance (u r : ℝ) (hu : 530 ≤ u) (hr : 0 ≤ r)
    (h : 126*(u-569)^2 + 4*u^2*r ≤ 10000) : r ≤ 9/1000 := by
  have hp : (530:ℝ)^2 ≤ u^2 := by nlinarith
  linarith only [h,sq_nonneg (u-569),mul_le_mul_of_nonneg_right hp hr]

theorem index (j u : ℝ) (hj : 2 ≤ j) (hm : 0 ≤ u) (hu : u ≤ 630/569)
    (h : j^2 ≤ u^7) : False := by
  nlinarith only [hj,h,pow_le_pow_left₀ hm hu 7]

theorem scalar (h : ℝ) (hl : -9/100 ≤ h) (hu : h ≤ 9/100) :
    1-6*h+15.96*h^2 ≤ 1/(1+h)^6 := by
  have hp : 0 < 1+h := by linarith
  have aux : 1-6*h+21*h^2-56*h^3 ≤ 1/(1+h)^6 := by
    rw [le_div_iff₀ (by positivity)]
    have he : 1-(1-6*h+21*h^2-56*h^3)*(1+h)^6 =
        h^4*(56*(1+h)^5+35*(1+h)^4+20*(1+h)^3+10*(1+h)^2+4*(1+h)+1) := by ring
    exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤
      h^4*(56*(1+h)^5+35*(1+h)^4+20*(1+h)^3+10*(1+h)^2+4*(1+h)+1)))
  linarith only [aux,mul_le_mul_of_nonneg_right hu (sq_nonneg h)]

noncomputable def err (x : ℝ) := log (1+x)-x+11/20*x^2
theorem slope (x : ℝ) (hx : -9/100 ≤ x) :
    HasDerivAt err (x*(1+11*x)/(10*(1+x))) x := by
  have hp : 0 < 1+x := by linarith
  have h := hasDerivAt_id' x
  convert (((h.const_add 1).log hp.ne').sub h).add ((h.pow 2).const_mul (11/20)) using 1 <;> try rfl
  norm_num
  field_simp
  ring

theorem logarithm (x : ℝ) (hx : -9/100 ≤ x) :
    -log (1+x) ≤ -x+11/20*x^2 := by
  have hz : err 0 = 0 := by norm_num [err]
  have hf : DifferentiableOn ℝ err (Set.Ici (-9/100)) :=
    fun y hy => (slope y hy).differentiableAt.differentiableWithinAt
  suffices err 0 ≤ err x by rw [hz] at this; unfold err at this; linarith
  rcases le_total x 0 with h|h
  · have d := hf.mono (show Set.Icc (-9/100:ℝ) 0 ⊆ Set.Ici (-9/100) from Set.Icc_subset_Ici_self)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) d.continuousOn
      (d.mono interior_subset) ?_ ⟨hx,h⟩ ⟨by norm_num,le_rfl⟩ h
    intro y hy
    obtain ⟨a,b⟩ := (show y ∈ Set.Icc (-9/100:ℝ) 0 from interior_subset hy)
    rw [(slope y a).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg b (by linarith)) (by linarith)
  · have d := hf.mono (Set.Ici_subset_Ici.mpr (show (-9/100:ℝ) ≤ 0 by norm_num))
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) d.continuousOn
      (d.mono interior_subset) ?_ (show (0:ℝ) ≤ 0 from le_rfl) h h
    intro y hy
    have hy0 : 0 ≤ y := interior_subset hy
    rw [(slope y (by linarith)).deriv]
    positivity

theorem distortion (r s : ℝ) (hr : 0 < r) (hu : r ≤ 9/1000)
    (hs : 0 ≤ s) (hmax : s ≤ 60001/10000) (spec : Fin 7 → ℝ)
    (hz : ∑ i, spec i = 0) (hq : ∑ i, (spec i)^2 = r)
    (hl : ∀ i, -9/100 ≤ spec i) :
    exp (s/7 * ∑ i, -log (1+spec i)) ≤ 1+48/100*r := by
  have he : ∑ i, -log (1+spec i) ≤ 11/20*r := by
    have h := sum_le_sum (s := univ) (fun i _ => logarithm (spec i) (hl i))
    rw [sum_add_distrib,sum_neg_distrib,sum_neg_distrib,← mul_sum,hz,hq,neg_zero,zero_add] at h
    simpa only [sum_neg_distrib] using h
  have hb : s/7 * (11/20*r) ≤ 59/125*r := by
    linarith only [hr,mul_le_mul_of_nonneg_right hmax hr.le]
  apply le_trans (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ s/7)).trans hb))
  refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith only [hr,mul_le_mul_of_nonneg_right hu hr.le]

theorem shell {ι : Type} (T : Finset ι) (x : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (hn : 0 < T.card) (hz : ∑ i ∈ T, x i = 0)
    (hq : ∑ i ∈ T, x i ^ 2 = T.card * (2*r/63))
    (hh : ∀ i ∈ T, -9/100 ≤ x i ∧ x i ≤ 9/100) :
    T.card * (1+49/100*r) < ∑ i ∈ T, 1/(1+x i)^6 := by
  have e := sum_le_sum (s := T) (fun i hi => scalar (x i) (hh i hi).1 (hh i hi).2)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,hz,hq] at e
  have hc : 0 < (T.card:ℝ) := by exact_mod_cast hn
  linarith only [e,mul_pos hc hr]
end E7Stability

#print axioms E7Stability.fork
#print axioms E7Stability.trace
#print axioms E7Stability.variance
#print axioms E7Stability.index
#print axioms E7Stability.scalar
#print axioms E7Stability.slope
#print axioms E7Stability.logarithm
#print axioms E7Stability.distortion
#print axioms E7Stability.shell
