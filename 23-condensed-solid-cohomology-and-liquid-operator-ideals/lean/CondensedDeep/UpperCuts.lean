import CondensedDeep.UpperPack
import CondensedDeep.UpperBarrier

/-! A simultaneous choice between the coordinate and the 15-row cuts. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}
variable {U V X b : ℝ}

lemma target_numeric : 119/100 ≤ target := by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) target_pos.le
  rw [target_cube]
  norm_num [discount]

lemma cap_credit (B : Band) (hq : 0 < Q) :
    potential (B.tail*Q) ≤ B.cost*potential Q := by
  have hh := potential_nn Q
  have hc := B.cost_pos
  have ht := B.tail_pos
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [potential_cube (by positivity),mul_pow,mul_pow,potential_cube hq.le]
  exact mul_le_mul_of_nonneg_right B.tail_cost (sq_nonneg Q)

lemma cost_fits (B : Band) (hq : 0 < Q) (hu : 0 < U)
    (hx : 0 ≤ X) (hb : 0 < b) (he : b^3 = 1-gainRate*X/U) (hf : B.portion*U ≤ X) :
    B.fee*potential P*potential Q/U*X ≤
      (1-b)*target*potential P*(potential Q-potential (B.tail*Q)) := by
  have hh := potential_nn Q
  have hg := potential_nn P
  have hg' : 0 ≤ gainRate := by norm_num [gainRate]
  have hcap : b ≤ B.cap := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) B.cap_pos.le
    rw [he]
    apply le_trans _ B.cap_cube
    rw [sub_le_sub_iff_left,le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left hf hg']
  have hxb : 0 ≤ 1-b := by
    apply sub_nonneg.mpr
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) zero_le_one
    rw [he,one_pow]
    exact sub_le_self _ (div_nonneg (mul_nonneg hg' hx) hu.le)
  have hk : gainRate*X/U ≤ (1-b)*(1+B.cap+B.cap^2) := by
    have hc := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (1:ℝ)) hcap)
      (pow_le_pow_left₀ hb.le hcap 2)) hxb
    linarith only [he,hc]
  have hfee := B.fee_bound
  have hcost : 0 ≤ 1-B.cost := by
    have hc := B.cap_pos
    have hf' := B.fee_pos
    exact (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hfee)
      (mul_nonneg hg' (by norm_num))).le
  have hcheap : B.fee*X/U ≤ (1-b)*target*(1-B.cost) := by
    apply le_of_mul_le_mul_left _ (show 0 < gainRate by norm_num [gainRate])
    have hs := mul_le_mul_of_nonneg_left hk B.fee_pos.le
    have hh' := mul_le_mul_of_nonneg_left hfee hxb
    have hz := mul_le_mul_of_nonneg_right target_numeric
      (show 0 ≤ (1-b)*gainRate*(1-B.cost) by positivity)
    rw [div_eq_mul_inv] at hs ⊢
    linarith only [hs,hh',hz]
  have hlim := mul_le_mul_of_nonneg_left (cap_credit B hq)
    (mul_nonneg (mul_nonneg hxb target_pos.le) hg)
  have hmul := mul_le_mul_of_nonneg_right hcheap (mul_nonneg hg hh)
  rw [div_eq_mul_inv] at hmul ⊢
  linarith only [hmul,hlim]

lemma cut_contradiction (B : Band) (hq : 0 < Q) (hu : 0 < U) (hx : B.portion*U ≤ X)
    (he : b^3 = 1-gainRate*X/U) (hlo : 27/16*discount^6*Q^2 ≤ L^3 * V)
    (hhi : L^3 * V ≤ 27/16*(Q^2-(1-b^3)*(B.tail*Q)^2)) : False := by
  have hg : 0 ≤ gainRate := by norm_num [gainRate]
  have hc : b^3 ≤ 1-gainRate*B.portion := by
    rw [he,sub_le_sub_iff_left,le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left hx hg]
  linarith only [hlo,hhi,mul_le_mul_of_nonneg_right hc (sq_nonneg (B.tail*Q)),
    mul_lt_mul_of_pos_right B.strict (sq_pos_of_pos hq)]

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}
variable [DecidableEq I] [DecidableEq J]

lemma joint_cut (ha : Profile u s (rateAt Q V) P U)
    (hb : Profile v t (rateAt P U) Q V)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i, ∀ j, |C i j| ≤ u i) :
    ∃ l ⊆ t, l.Nonempty ∧ Fits (block φ C z s l)
      (target*credit u s*(credit v t-credit v (t \ l))) := by
  have hp := ha.positive
  have hq := hb.positive
  have hu := ha.active
  have hbal : P^2*mass v t ≤ 100002/100000*(Q^2*U) := by
    have hk := hb.upper
    rw [rate_cube hp.le hu,div_mul_eq_mul_div,div_le_iff₀ hu] at hk
    rw [hb.weight]
    unfold discount at hk
    linarith only [hk,mul_pos (sq_pos_of_pos hq) hu]
  obtain ⟨X,B,hx,hx',hx'',hw⟩ := pack_uniform ha hb.nonneg hq hbal hφ hz hC
  have hg : gainRate < 1 := by norm_num [gainRate]
  have hdis : 0 < U - gainRate*X := by
    linarith only [hx',mul_lt_mul_of_pos_right hg hu,
      mul_le_mul_of_nonneg_left hx' (show 0 ≤ gainRate by norm_num [gainRate])]
  let b := root (1-gainRate*X/U)
  have hpos : 0 < 1-gainRate*X/U := by rw [sub_pos,div_lt_iff₀ hu,one_mul]; linarith only [hdis]
  have hb' : 0 < b := root_pos hpos
  have he : b^3 = 1-gainRate*X/U := root_cube hpos.le
  have hd := cost_fits (P := P) B hq hu hx hb' he hx''
  have hdisc : root (U-gainRate*X) = b * root U := by
    unfold b
    rw [← root_mul hpos.le hu.le,sub_mul,one_mul,div_mul_cancel₀ _ hu.ne']
  by_contra! hn
  apply cut_contradiction B hq hu hx'' he hb.lower
  rw [← hb.weight]
  conv_rhs => rhs; lhs; rw [← hb.length]
  have hs : 0 ≤ B.tail*Q := mul_nonneg B.tail_pos.le hq.le
  apply two_cut_dual hb.nonneg hb.pos hb' hs (by rw [hb.length]; exact mul_le_of_le_one_left hq.le B.tail_le) hb.bad
  intro l hl hn'
  have hk := hw l hl
  have ht := hk.toFits hb.nonneg hz hdis
  rw [hdisc] at ht
  have hm := lt_of_not_ge fun hle => hn l hl hn' (ht.mono hle)
  rw [show credit u s = potential P by rw [credit,ha.length]] at hm
  have ht' : credit v t = potential Q := congrArg potential hb.length
  rw [ht'] at hm ⊢
  unfold rateAt
  have hr := root_pos hu
  field_simp
  linarith only [hm,hd]

end CondensedDeep
