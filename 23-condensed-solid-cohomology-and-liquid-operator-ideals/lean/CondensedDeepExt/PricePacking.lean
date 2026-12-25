import CondensedDeepExt.PriceBands

noncomputable section

namespace CondensedDeepExt.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {P Q U V L R : ℝ}

lemma scale_pos : 0 < scale := by norm_num [scale]

lemma scale_price : target ≤ scale^2*price := by
  have hk : 0 < K := root_pos (by norm_num)
  unfold target price factor discount scale
  linarith only [hk]

lemma rescaled_atom {Y A : ℝ} (hy : 0 ≤ Y) (h : root Y * root V ≤ A*Y) :
    root (scale^3 * Y)*root V ≤ A/scale^2 * (scale^3 * Y) := by
  have hs := scale_pos
  have he : root (scale^3) = scale := by
    apply (pow_left_inj₀ (root_nn (by positivity)) hs.le (by decide : 3 ≠ 0)).mp
    exact root_cube (by positivity)
  rw [root_mul (by positivity) hy,he,show A/scale^2 * (scale^3 * Y) = scale * (A*Y) by field_simp,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left h hs.le

lemma scaled_cost {X b : ℝ} (B : Band) (hq : 0 < Q) (hu : 0 < U)
    (hx : 0 ≤ X) (hb : 0 < b) (he : b^3 = 1-gainRate*X/U) (hf : B.portion*U ≤ X) :
    B.fee*potential P*potential Q/U/scale^2*X ≤
      (1-b)*price*potential P*(potential Q-potential (B.tail*Q)) := by
  have hh := cost_fits (P := P) B hq hu hx hb he hf
  have hb' : 0 ≤ 1-b := by
    apply sub_nonneg.mpr
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) zero_le_one
    rw [one_pow,he]
    exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num [gainRate]) hx) hu.le)
  have ht := sub_nonneg.mpr (potential_mono (mul_nonneg B.tail_pos.le hq.le)
    (mul_le_of_le_one_left hq.le B.tail_le))
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos scale_pos)]
  linarith only [hh,mul_le_mul_of_nonneg_right scale_price
    (mul_nonneg (mul_nonneg hb' (potential_nn P)) ht)]

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}

variable [DecidableEq I]

theorem buy_direction {k : ℕ} (B : Band)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i, ∀ j, |C i j| ≤ u i)
    (hp : 0 < P) (hq : 0 < Q) (hu' : 0 < U) (hm : mass u s = U)
    (hbal : P^2*mass v t ≤ 100002/100000*(Q^2*U))
    (hps : p ⊆ s) (hc : p.card = 15*k)
    (hscale : scale^3*B.density^2 ≤ (B.density+1/10000)^2)
    (hd : (↑(15*k):ℝ)*(B.density+1/10000)^2*U^2 ≤ P^2*mass u p) :
    Packed v z t (block φ C z s t)
      (B.fee*potential P*potential Q/U/scale^2*mass u p) (U-gainRate*mass u p) := by
  let A := B.fee*potential P*potential Q/U/scale^2
  let Y := 15 * B.density^2*U^2/P^2
  have hs := scale_pos
  have hρ := B.dens_pos
  have hy : 0 < Y := by unfold Y; positivity
  have hh : 15*B.density^2*U^2 ≤ P^2*Y := by
    unfold Y
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hp).ne']
  have hatom := rescaled_atom hy.le (vote_cost B hp hq hu' (mass_nn hv _) hy.le hbal hh)
  have hk : (k:ℝ)*(scale^3 * Y) ≤ mass u p := by
    unfold Y
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hp)]
    push_cast at hd
    linarith only [hd,mul_le_mul_of_nonneg_right hscale (show 0 ≤ (k:ℝ)*U^2 by positivity)]
  have hA : 0 ≤ A := by
    unfold A
    exact div_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg B.fee_pos.le (potential_nn _)) (potential_nn _)) hu'.le) (sq_nonneg _)
  have hr : mass u (s \ p)+mass u p = U :=
    (show mass u (s \ p)+mass u p = mass u s from sum_sdiff hps).trans hm
  have hvote := pack_many hu hv hφ hz hC (mul_pos (pow_pos hs 3) hy) hatom k hc
  rw [block_rows hps]
  refine (hvote.add hv (pack_none hv hφ (fun i _ j _ => hC i j))).mono hv ?_ ?_
  · change A/3*(mass u p + 2*k*(scale^3*Y))+0 ≤ A*mass u p
    linarith only [mul_le_mul_of_nonneg_left hk hA]
  linarith only [hr]

end CondensedDeepExt.Price
