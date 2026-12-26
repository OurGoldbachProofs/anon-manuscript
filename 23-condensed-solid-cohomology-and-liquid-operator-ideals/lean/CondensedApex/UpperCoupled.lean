import CondensedApex.UpperTransport
import CondensedApex.UpperForce
import CondensedApex.UpperCharge

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}
  {m R l c H r N Z : ℝ}

lemma Terms.exclude (B : Terms m R l c H r) {A F : ℝ}
    (h₁ : (A+5/7*F*r^6)^5 ≤ (482/1000000)^5*r^13)
    (h₂ : 12*(l*R)*r^4*(2/3*H-2/7*r^2) ≤ A+5/7*F*r^6) : False := by
  have hr := B.scale
  have hu : (A+5/7*F*r^6)^5 < (12*(l*R)*r^4*(2/3*H-2/7*r^2))^5 := by
    linarith only [h₁,mul_lt_mul_of_pos_right B.saving (pow_pos hr 13)]
  exact (show A+5/7*F*r^6 < 12*(l*R)*r^4*(2/3*H-2/7*r^2) from
    (Odd.strictMono_pow (by decide : Odd 5)).lt_iff_lt.mp hu).not_ge h₂

variable [DecidableEq I] [DecidableEq J]

theorem joint_contradiction (hu : Axis u s (unitFee v t)) (hv : Axis v t (unitFee u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (miss : ∀ (b : Finset J), b ⊆ t → ∀ q : ℝ,
      Fits (block φ M z s b) (q*budget u s v t) →
      ∀ p ⊆ s, 1 ≤ q + cost u s (unitFee v t) p *
        root (load v t (unitFee u s) (t \ b)/load v t (unitFee u s) t) +
        potential (height u s (s \ p))*potential (height v t (t \ b))) : False := by
  obtain ⟨hd,hb,hbal,hcap,_⟩ := control hu hv
  have hx := hu.reserve_nn zero_le_one
  have hy := hv.reserve_nn zero_le_one
  rw [hu.reserve_one] at hx
  rw [hv.reserve_one] at hy
  obtain ⟨k,p,m,R,l,c,H,r,hp,hc,B,hR,hm⟩ := purchase hu (by linarith only [hd,hy]) hb
  let Y := unitFee u s
  let X := unitFee v t
  let Q := fun w => cost v t Y (large v t Y w)
  let F := reserveCost (load u s X s) (load v t Y t)
  have hf : 0 ≤ F := add_nonneg (mul_nonneg (by norm_num) hx) (mul_nonneg (by norm_num) hy)
  have payFull (w) : Fits (block φ M z s (large v t Y w)) (Q w * budget u s v t) := by
    unfold Q Y
    rw [fee_pay hu.length hv.length hu.pos,mul_comm]
    exact by_cols hv.nn hφ hz (fun i _ j _ => hM i j)
  have step (w : ℝ) (hw : 0 < w) (D : ℝ) (hd' : 0 ≤ D)
      (hs : Fits (block φ M z s (large v t Y w)) ((Q w-D)*budget u s v t)) :
      reserve v t Y w ≤ 180/13*w^3*gap v t Y w + F*w^6 - 24/5*w^4*D := by
    have h := miss _ (large_sub w) _ hs
    apply flux hu hv hd hw _ hd'
    · have he := h ∅ (empty_subset _)
      have hz' : cost u s X ∅ = 0 := by simp [cost,pay]
      have h₁ : potential (height u s s) = 1 :=
        mul_right_cancel₀ hu.credit_pos.ne' ((height_credit hu.length s).trans (one_mul _).symm)
      change cost u s (unitFee v t) ∅ = 0 at hz'
      rw [hz',zero_mul,add_zero,rem_large,sdiff_empty,h₁,one_mul] at he
      rw [hv.gap_eq]
      unfold Q Y at he
      linarith only [mul_le_mul_of_nonneg_left he hw.le,
        potential_tangent hw.le (height_nn v t (small v t (unitFee u s) w))]
    · intro x _
      have he := h _ (large_sub (u := u) (L := X) x)
      rw [rem_large,rem_large] at he
      exact he
  have hupper := transport_debit hv hf hcap (fun w hw => by
    simpa only [mul_zero,sub_zero] using step w hw 0 le_rfl (by
      rw [sub_zero]; exact payFull w)) B.scale (B.small.trans (by norm_num))
  apply B.exclude hupper
  refine forced_lower hv (mul_pos B.low.1 B.Rpos).le B.leverage B.scale ?_
  intro w hw hw'
  let D := l*R*(Q w-1+H)
  have hq := budget_pos hu.nn hv.nn hu.pos hv.pos
  have hs : Fits (block φ M z s (large v t Y w)) ((Q w-max D 0)*budget u s v t) := by
    rcases le_total (Q w-1+H) 0 with h|h
    · have he : D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_pos B.low.1 B.Rpos).le h
      rw [max_eq_right he,sub_zero]
      exact payFull w
    have he : 0 ≤ D := mul_nonneg (mul_pos B.low.1 B.Rpos).le h
    rw [max_eq_left he]
    have hh := column_offer hu hv (by linarith only [hd,hx]) hbal hφ hz hM B k hp hc hR hm
      (hw'.le.trans B.small)
    exact hh.mono (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR B.low.1.le) h) _) hq.le)
  exact (step w hw _ (le_max_right ..) hs).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (le_max_left D 0) (by positivity)) _)

end CondensedApex.Scale
