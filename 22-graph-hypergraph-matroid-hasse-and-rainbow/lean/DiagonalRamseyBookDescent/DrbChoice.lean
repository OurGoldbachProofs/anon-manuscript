import Mathlib
import DiagonalRamseyBookDescent.DrbPrices

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {V : Type} {n m e : ℕ} {X Y : Finset V} {A : V → V → ℝ} {w : V → ℝ}

theorem oneRowBound (n : ℕ) (A : V → V → ℝ) (i : V) (Y : Finset V) (hw : 0 ≤ w)
    (ha : ∀ j ∈ Y, A i j ≤ 1) (mp : 0 < mass n Y w) :
    (max (row n A Y w i) 0)^(n+1) ≤ (Y.card:ℝ) * mass n Y w ^ n := by
  let S := ∑ j ∈ Y, w j ^ n
  have sn : 0 ≤ S := Finset.sum_nonneg fun j _ => pow_nonneg (hw j) n
  have r : max (row n A Y w i) 0 ≤ S :=
    max_le (Finset.sum_le_sum fun j hj =>
      mul_le_of_le_one_right (pow_nonneg (hw j) n) (ha j hj)) sn
  refine (pow_le_pow_left₀ (le_max_right _ _) r _).trans ?_
  rcases sn.eq_or_lt with e|sp
  · rw [← e,zero_pow (Nat.succ_ne_zero _)]
    positivity
  let y := mass n Y w / S
  have t := Finset.sum_le_sum (s := Y) (fun j _ => tangentPower n (hw j) (div_nonneg mp.le sp.le))
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum] at t
  change ((n:ℝ)+1)*S*y ≤ (Y.card:ℝ)*y^(n+1)+(n:ℝ)*mass n Y w at t
  rw [mul_assoc, show S*y = mass n Y w by unfold y; field_simp] at t
  have e : mass n Y w ≤ (Y.card:ℝ)*y^(n+1) := by linarith only [t]
  unfold y at e
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos sp _), pow_succ (mass n Y w)] at e
  apply le_of_mul_le_mul_left _ mp
  linarith only [e]

theorem chargeSplit (P B : V → Prop) [DecidablePred P] [DecidablePred B]
    {p L M a h s c d : ℝ} (hc : ticket n m e p L M a h s c d)
    (hw : 0 ≤ w) (h1 : mass n Y w = 1)
    (hm : ∀ v : V → ℝ, 0 ≤ v →
      energy m X (row n A Y v) ≤ mass n Y v ^ (n*(e+1)) * energy m X (row n A Y w))
    (hF : 0 < energy m X (row n A Y w)) (hq : p ≤ mass n (Y.filter P) w)
    (hr : energy m (X.filter fun i => ¬B i) (row n A (Y.filter P) w) ≤
      L * mass n (Y.filter P) w ^ (n*(e+1)) * energy m X (row n A Y w))
    (hb : ∀ z : V → ℝ, 0 ≤ z → energy m (X.filter B) (row n A Y z) ≤
      M * mass n Y z ^ (n*(e+1)) * energy m X (row n A Y w)) : False := by
  obtain ⟨hn,deg,hp,ha,hh,hs,hM,hc0,hl,hm1,hs1,hcost⟩ := hc
  let q := mass n (Y.filter P) w
  let F := energy m X (row n A Y w)
  let f := row n A Y w
  let g := row n A (Y.filter P) w
  have eq : e+n*(e+1) = m := by nlinarith
  have hm0 : 0 < m := by nlinarith
  have q0 := hp.trans_le hq
  have r1 := mul_le_mul_of_nonneg_right (hl.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hq e)
      (mul_pos hc0 (pow_pos ha m)).le)) (pow_nonneg q0.le (n*(e+1)))
  rw [mul_assoc (c*a^m), ← pow_add,eq] at r1
  have r := redCharge f g _ hp hq ha hc0 hF (le_refl (c*a^m))
    (hr.trans (mul_le_mul_of_nonneg_right r1 hF.le))
  have hu : 0 < h^n-1 := sub_pos.mpr (one_lt_pow₀ hh hn.ne')
  obtain ⟨t,ht,te,tm⟩ := tiltCost hn hh hp hq
  have htilt := tiltNonneg P ht hw
  have m0 := massNonneg n Y htilt
  have mt : mass n Y (tilt P t w) ≤ 1+(h^(n+1)-1)*p := by
    rw [tiltMass,h1]
    exact tm
  have b := hb _ htilt
  have b1 := b.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m0 mt (n*(e+1))) hM.le).trans hm1) hF.le)
  rw [tiltRow,te] at b1
  have bc := blueCharge hm0 f g _ hu hs hs1 b1
  have he : energy m (X.filter fun i => ¬B i) f + energy m (X.filter B) f = F :=
    (add_comm _ _).trans (Finset.sum_filter_add_sum_filter_not X B _)
  have ht2 : pairing m (X.filter fun i => ¬B i) f g + pairing m (X.filter B) f g = q*F := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not X B _).trans (peakBalance hn deg P hw h1 hm)
  exact chargeContradiction hF he ht2 (hp.trans_le hq) hcost r bc

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.oneRowBound
#print axioms DiagonalRamseyBookDescent.chargeSplit
