import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

noncomputable section
namespace E6FamilyStability
open Real

def gain (s b a c t r : ℝ) : ℝ :=
  s*(s-3)*r/48+(s/18-b*(1-a)/60)*t-b*a*r/300+(25*b*a/1152-c)*r^2

theorem blend (s b c t r a h : ℝ) (hl : 1/2 ≤ a) (hu : a ≤ h) (hh : 1/2 < h)
    (u : r/250 < gain s b (1/2) c t r) (v : r/250 < gain s b h c t r) :
    r/250 < gain s b a c t r := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ h-1/2 by linarith)
  have p := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr u.le)
  unfold gain at *
  rcases hl.eq_or_lt with e|e
  · rw [← e]; exact mul_lt_mul_of_pos_left u (by linarith)
  linarith only [p,mul_pos (sub_pos.mpr e) (sub_pos.mpr v)]

theorem margins (r t a : ℝ) (hr : 0 < r) (hb : r ≤ 21/200)
    (ht : -(3/10)*r ≤ t ∧ t ≤ (3/10)*r) (hl : 1/2 ≤ a) (hu : a ≤ 1) :
    (a ≤ 3/5 → r/250 < gain 4 20 a (1/3) t r) ∧
    r/250 < gain 5 35 a (45/100) t r ∧ r/250 < gain 6 56 a (59/100) t r := by
  have hsq := mul_le_mul_of_nonneg_right hb hr.le
  refine ⟨fun ha => blend _ _ _ _ _ _ _ hl ha (by norm_num) ?_ ?_,
    blend _ _ _ _ _ _ _ hl hu (by norm_num) ?_ ?_,
    blend _ _ _ _ _ _ _ hl hu (by norm_num) ?_ ?_⟩ <;>
    unfold gain <;> linarith only [hr,ht.1,ht.2,hsq,sq_nonneg r]

theorem integerEnergy (r t a s b c V D : ℝ) (hr : 0 < r) (hb : r ≤ 21/200)
    (ht : -(3/10)*r ≤ t ∧ t ≤ (3/10)*r) (hl : 1/2 ≤ a) (hu : a ≤ 1)
    (cases : (s=4 ∧ b=20 ∧ c=1/3 ∧ a ≤ 3/5) ∨ (s=5 ∧ b=35 ∧ c=45/100) ∨
      (s=6 ∧ b=56 ∧ c=59/100))
    (hV : 1+s*(s+1)*r/48-b*((1-a)*t/60+a*(r/300-25*r^2/1152)) ≤ V)
    (hD : D ≤ 1+s*r/12-s*t/18+c*r^2) : D+r/250 < V := by
  have g : r/250 < gain s b a c t r := by
    obtain ⟨f,g,k⟩ := margins r t a hr hb ht hl hu
    rcases cases with ⟨rfl,rfl,rfl,e⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact f e
    · exact g
    · exact k
  unfold gain at g
  linarith only [g,hV,hD]

theorem cubic (x : ℝ) :
    1-x+x^2/2-x^3/6 ≤ exp (-x) := by
  have h : ∀ y : ℝ, 0 ≤ y → 1+y+y^2/2+y^3/6 ≤ exp y := by
    intro y hy
    have t := Real.sum_le_exp_of_nonneg hy 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    linarith
  rcases le_total x 0 with hx|hx
  · linarith only [h (-x) (by linarith)]
  let f := fun y : ℝ => exp (-y) - (1-y+y^2/2-y^3/6)
  have d (y : ℝ) : HasDerivAt f (-exp (-y) + 1-y+y^2/2) y := by
    unfold f
    have a := hasDerivAt_id' y
    convert (a.neg.exp.sub (((a.const_sub 1).add ((a.pow 2).div_const 2)).sub
      ((a.pow 3).div_const 6))) using 1
    simp only [Pi.neg_apply]
    ring
  have e (y : ℝ) (h0 : 0 ≤ y) : exp (-y) ≤ 1-y+y^2/2 := by
    let g := fun z : ℝ => 1-z+z^2/2-exp (-z)
    have der (z : ℝ) : HasDerivAt g (exp (-z)-1+z) z := by
      have a := hasDerivAt_id' z
      unfold g
      convert (((a.const_sub 1).add ((a.pow 2).div_const 2)).sub a.neg.exp) using 1
      simp only [Pi.neg_apply]
      ring
    have mg : Monotone g := monotone_of_deriv_nonneg (fun z => (der z).differentiableAt)
      (fun z => by rw [(der z).deriv]; linarith [Real.add_one_le_exp (-z)])
    have he := mg h0
    simp only [g,neg_zero,Real.exp_zero] at he
    linarith
  have mf : MonotoneOn f (Set.Ici 0) := by
    have hd : Differentiable ℝ f := fun z => (d z).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn hd.differentiableOn ?_
    intro z hz
    rw [(d z).deriv]
    linarith [e z (interior_subset hz)]
  have hh := mf (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f,neg_zero,Real.exp_zero] at hh
  linarith

theorem gaussian {ι : Type} (S : Finset ι) (h : ι → ℝ) (q r D : ℝ)
    (hq : 10 ≤ q) (hu : q ≤ 12) (hr : 0 < r) (hb : r ≤ 21/200)
    (hn : S.card = 72) (hz : ∑ i ∈ S, h i = 0) (hs : ∑ i ∈ S, h i ^ 2 = 3*r)
    (hh : ∀ i ∈ S, h i ≤ 2/25) (hd' : D ≤ 1+1.36*r) :
    72*D*(1+0.04*r) < ∑ i ∈ S, exp (-(q*h i)) := by
  have H (i : ι) (hi : i ∈ S) : 1-q*h i+34*h i^2 ≤ exp (-(q*h i)) := by
    have hq0 : 0 < q := by linarith
    have u : q*h i ≤ 24/25 := by linarith [mul_le_mul_of_nonneg_left (hh i hi) hq0.le]
    have v : (100:ℝ) ≤ q^2 := by nlinarith
    apply le_trans _ (cubic _)
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (q*h i)),
      mul_le_mul_of_nonneg_right v (sq_nonneg (h i))]
  have hsum := Finset.sum_le_sum H
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    hn,← Finset.mul_sum,← Finset.mul_sum,hz,hs] at hsum
  norm_num at hsum
  linarith only [hr,hsum,hd',mul_le_mul_of_nonneg_right hd' hr.le,
    mul_le_mul_of_nonneg_right hb hr.le]
end E6FamilyStability

#print axioms E6FamilyStability.blend
#print axioms E6FamilyStability.margins
#print axioms E6FamilyStability.integerEnergy
#print axioms E6FamilyStability.cubic
#print axioms E6FamilyStability.gaussian
