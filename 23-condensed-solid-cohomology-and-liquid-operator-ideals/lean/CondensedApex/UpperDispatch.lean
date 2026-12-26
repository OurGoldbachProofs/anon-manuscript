import CondensedApex.UpperDense

noncomputable section
namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 5000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}

variable [DecidableEq I] [DecidableEq J]

theorem dispatch (hu : Axis u s (unitFee v t)) (hv : Axis v t (unitFee u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (miss : ∀ (b : Finset J), b ⊆ t → ∀ q : ℝ,
      Fits (block φ M z s b) (q*budget u s v t) →
      ∀ p ⊆ s, 1 ≤ q + cost u s (unitFee v t) p *
        root (load v t (unitFee u s) (t \ b)/load v t (unitFee u s) t) +
        potential (height u s (s \ p))*potential (height v t (t \ b))) : False := by
  obtain ⟨hd,hb,hbal,hx,hy⟩ := control hu hv
  let Y := unitFee u s
  let X := unitFee v t
  let Q := fun w => cost v t Y (large v t Y w)
  let b := reserve u s X (3/4)
  let d := 1-load v t Y t
  have hd₁ : 1-load u s X s ≤ 594/1000000 := by
    unfold X
    linarith only [hd,hy,sq_nonneg (density u s)]
  have hd₂ : 1-load v t Y t ≤ 594/1000000 := by
    unfold Y
    linarith only [hd,hx,sq_nonneg (density u s)]
  have hb₀ : 0 ≤ b := hu.reserve_nn (by norm_num)
  have full (w) : Fits (block φ M z s (large v t Y w)) (Q w * budget u s v t) := by
    unfold Q Y
    rw [fee_pay hu.length hv.length hu.pos,mul_comm]
    exact by_cols hv.nn hφ hz (fun i _ j _ => hM i j)
  have step (w : ℝ) (hw : 0 < w) (D : ℝ)
      (hs : Fits (block φ M z s (large v t Y w)) ((Q w-max D 0)*budget u s v t)) :
      reserve v t Y w ≤ 180/13*w^3*gap v t Y w + premium b d*w^6 - 24/5*w^4*D ∧
      reserve v t Y w ≤ 90/7*w^3*gap v t Y w + extra b d*w^6 := by
    have h := miss _ (large_sub w) _ hs
    have hp : 0 ≤ gap v t Y w-w*max D 0 := by
      have he := h ∅ (empty_subset _)
      have hz' : cost u s (unitFee v t) ∅ = 0 := by simp [cost,pay]
      have h₁ : potential (height u s s) = 1 :=
        mul_right_cancel₀ hu.credit_pos.ne' ((height_credit hu.length s).trans (one_mul _).symm)
      rw [hz',zero_mul,add_zero,rem_large,sdiff_empty,h₁,one_mul] at he
      unfold Q Y at he
      unfold Y
      rw [hv.gap_eq]
      linarith only [mul_le_mul_of_nonneg_left he hw.le,
        potential_tangent hw.le (height_nn v t (small v t (unitFee u s) w))]
    have hc : Scale.JointCut u s X v t Y w (max D 0) := by
      intro x _
      have he := h _ (large_sub (u := u) (L := X) x)
      rw [rem_large,rem_large] at he
      exact he
    have he := compare_flux hu hv hd hw hc (le_max_right ..) hp
    exact ⟨he.1.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left D 0)
      (by positivity)) _),he.2⟩
  have free (w) (hw : 0 < w) :
      reserve v t Y w ≤ 180/13*w^3*gap v t Y w + premium b d*w^6 ∧
      reserve v t Y w ≤ 90/7*w^3*gap v t Y w + extra b d*w^6 := by
    simpa only [mul_zero,sub_zero] using step w hw 0 (by
      rw [max_self,sub_zero]; exact full w)
  rcases le_total (density u s) (184/10000) with ha|ha
  · obtain ⟨k,p,m,R,l,c,H,r,hp,hc,B,hR,hm⟩ := purchase hu hd₁ (by linarith only [ha])
    have hb' : b ≤ 1-load u s X s := by
      have hh := hu.reserve_mono (a := 3/4) (b := 1) (by norm_num) (by norm_num)
      rw [hu.reserve_one] at hh
      exact hh
    have hc' : bound b d ≤ 1313/1000000 := by
      unfold bound d Y
      unfold X at hb'
      linarith only [hb',hd,hb₀]
    have hl := mul_pos B.low.1 B.Rpos
    refine finish hv (G := l*R*H) hb₀ hl B.leverage B.scale B.small free ?_ ?_
    · intro w hw hw'
      refine (step w hw _ ?_).1
      rcases le_total (Q w-1+H) 0 with hh|hh
      · have he := mul_nonpos_of_nonneg_of_nonpos hl.le hh
        rw [← mul_add,max_eq_right he,sub_zero]
        exact full w
      have he := mul_nonneg hl.le hh
      rw [← mul_add,max_eq_left he]
      have hf := column_offer hu hv hd₂ hbal hφ hz hM B k hp hc hR hm
        (hw'.le.trans (B.small.trans (by norm_num)))
      exact hf.mono (mul_le_mul_of_nonneg_right (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR B.low.1.le) hh) _)
        (budget_pos hu.nn hv.nn hu.pos hv.pos).le)
    · refine ((Odd.strictMono_pow (by decide : Odd 5)).monotone hc').trans_lt ?_
      convert B.saving using 1
      ring
  obtain ⟨p,r,a,b',R,F,q,hp,hc,H,hq,hq',hR,hv₀,hv₁,htri,ht⟩ :=
    choose_three hu hd hy hx ha hb
  refine finish hv hb₀ hv₀ hv₁ hq (hq'.trans (by norm_num)) free ?_ ht
  intro w hw hw'
  refine (step w hw _ ?_).1
  have hf := dense_offer hu hv hd₂ hbal hφ hz hM H hp hc hR htri (hw'.le.trans hq')
  rw [max_def]
  split
  · rw [sub_zero]
    exact full w
  exact hf

end CondensedApex.Roll
