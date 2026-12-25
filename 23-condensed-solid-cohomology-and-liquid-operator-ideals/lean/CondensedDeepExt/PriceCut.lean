import CondensedDeepExt.PricePacking

noncomputable section

namespace CondensedDeepExt.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {P Q U V L R : ℝ}

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {C : I → J → ℝ}

variable [DecidableEq I] [DecidableEq J]

lemma both_sides (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t)
    (ha : Bad u s (rate (total v t) (mass v t)) 0)
    (hb : Bad v t (rate (total u s) (mass u s)) 0) :
    let P := total u s
    let Q := total v t
    let U := mass u s
    let V := mass v t
    let x := ratio P U (rate Q V)
    let y := ratio Q V (rate P U)
    U ≤ 94/10000*P^2 ∧
    1-39/1000000 ≤ x ∧ rate Q V ^ 3 * U ≤ 27/16*P^2 ∧
    P^2*V ≤ 100002/100000*(Q^2*U) ∧
    ∃ k B d, Offer x y (U/P^2) k B d := by
  have hp := total_pos hu hs
  have hq := total_pos hv ht
  obtain ⟨hx,hx'⟩ := ratio_constraints hu hs (rate_pos hq ht) ha
  obtain ⟨hy,hy'⟩ := ratio_constraints hv ht (rate_pos hp hs) hb
  have hx'' : ratio (total u s) (mass u s) (rate (total v t) (mass v t)) ≤ 1 :=
    by linarith only [hx',sq_nonneg (mass u s/(total u s)^2)]
  have hy'' : ratio (total v t) (mass v t) (rate (total u s) (mass u s)) ≤ 1 :=
    by linarith only [hy',sq_nonneg (mass v t/(total v t)^2)]
  have hz := deficit_transfer hx hy (ratios_mul hp hq hs ht) hx' hy' hp hs
    (mass_ratio hp hq ht hx'')
  refine ⟨hz.1,?_,?_,?_,select_offer hp hs hz.1 hz.2.1 hz.2.2⟩
  · linarith only [hz.2.1,sq_nonneg (mass u s/(total u s)^2)]
  · rw [ratio,div_le_iff₀ (by positivity),one_mul] at hx''
    exact hx''
  · have hw := mass_ratio hq hp hs hy''
    unfold factor at hw
    field_simp at hw
    linarith only [hw,mul_pos (sq_pos_of_pos hq) hs]

lemma packed_cut (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (ht : 0 < mass v t)
    (ha : Bad u s (rate (total v t) (mass v t)) 0)
    (hb : Bad v t (rate (total u s) (mass u s)) 0)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j)
    (hC : ∀ i, ∀ j, |C i j| ≤ u i) :
    ∃ l ⊆ t, l.Nonempty ∧ Fits (block φ C z s l)
      (price*credit u s*(credit v t-credit v (t \ l))) := by
  let P := total u s
  let Q := total v t
  let U := mass u s
  let V := mass v t
  have hp : 0 < P := total_pos hu hs
  have hq : 0 < Q := total_pos hv ht
  obtain ⟨htop,hlo,hh,hbnd,k,B,d,hk⟩ := both_sides hu hv hs ht ha hb
  obtain ⟨hw,hx,hy,hm,hscale,hportion,hcurve⟩ := hk
  obtain ⟨p,hp',hc,hd⟩ := buy_rows hu hp hs (rate_pos hq ht) rfl rfl ha hlo hh htop
    hx (15*k) hw (add_pos B.dens_pos (by norm_num)) hm hcurve
  let X := mass u p
  have hX : X ≤ U := sum_le_sum_of_subset_of_nonneg hp' fun i _ _ => hu i
  have hX' : 0 ≤ X := mass_nn hu _
  have hpaid : B.portion*U ≤ X := by
    have he := pow_le_pow_left₀ B.dens_pos.le
      (show B.density ≤ B.density+1/10000 by linarith) 2
    change B.portion ≤ (↑(15*k):ℝ)*(U/P^2)*B.density^2 at hportion
    field_simp at hportion
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    change (↑(15*k):ℝ)*(B.density+1/10000)^2*U^2 ≤ P^2*X at hd
    linarith only [hd,mul_le_mul_of_nonneg_right hportion hs.le,
      mul_le_mul_of_nonneg_right he (show 0 ≤ (↑(15*k):ℝ)*U^2 by positivity)]
  have hg : 0 ≤ gainRate := by norm_num [gainRate]
  have hu' : 0 < U := hs
  have hres : 0 < U-gainRate*X := sub_pos.mpr
    ((mul_le_mul_of_nonneg_left hX hg).trans_lt (mul_lt_of_lt_one_left hu' (by norm_num [gainRate])))
  let b := root (1-gainRate*X/U)
  have hpos : 0 < 1-gainRate*X/U := by
    rw [sub_pos,div_lt_iff₀ hu',one_mul]
    exact sub_pos.mp hres
  have hb' : 0 < b := root_pos hpos
  have he : b^3 = 1-gainRate*X/U := root_cube hpos.le
  have hfee := scaled_cost (P := P) B hq hu' hX' hb' he hpaid
  have hres' : root (U-gainRate*X) = b*root U := by
    unfold b
    rw [← root_mul hpos.le hu'.le,sub_mul,one_mul,div_mul_cancel₀ _ hu'.ne']
  by_contra! hn
  have hdual : rate P U ^ 3*V ≤ 27/16*(Q^2-(1-b^3)*(B.tail*Q)^2) := by
    apply two_cut_dual hv (rate_pos hp hu') hb' (mul_nonneg B.tail_pos.le hq.le)
      (mul_le_of_le_one_left hq.le B.tail_le) hb
    intro l hl hn'
    have hv' : mass v l ≤ mass v t := sum_le_sum_of_subset_of_nonneg hl (fun j _ _ => hv j)
    have hh' := buy_direction B hu hv hφ hz hC hp hq hs rfl
      ((mul_le_mul_of_nonneg_left hv' (sq_nonneg P)).trans hbnd) hp' hc hscale hd
    have ht' := hh'.toFits hv hz hres
    rw [hres'] at ht'
    have hh'' := lt_of_not_ge fun hle => hn l hl hn' (ht'.mono hle)
    change price*potential P*(potential Q-credit v (t \ l)) < b*root U*pay v l +
      B.fee*potential P*potential Q/U/scale^2*X at hh''
    change rate P U*(potential Q-credit v (t \ l)) < b*pay v l+
      (1-b)*rate P U*(potential Q-potential (B.tail*Q))
    unfold rate
    have hroot := root_pos hu'
    field_simp
    linarith only [hh'',hfee]
  have hbl : b^3 ≤ 1-gainRate*B.portion := by
    rw [he,sub_le_sub_iff_left,le_div_iff₀ hu']
    linarith only [mul_le_mul_of_nonneg_left hpaid hg]
  change 1-gainRate*B.portion*B.tail^2 < ratio Q V (rate P U) at hy
  rw [ratio,lt_div_iff₀ (by positivity)] at hy
  linarith only [hy,hdual,mul_le_mul_of_nonneg_right hbl (sq_nonneg (B.tail*Q))]

end CondensedDeepExt.Price
