import CondensedFrontier.LowerCosts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

lemma segment {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    0 ≤ (b-x)^3 ∧ 0 ≤ (b-x)^2*(x-a) ∧ 0 ≤ (b-x)*(x-a)^2 ∧ 0 ≤ (x-a)^3 := by
  have h := sub_nonneg.mpr ha
  have k := sub_nonneg.mpr hb
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

def line (t : ℝ) := 177/100-405/1000*t

lemma segment_left {t : ℝ} (ha : 1/2 ≤ t) (hb : t ≤ 126/100) :
    (line t)^3+t^3 ≤ 4 ∧ (target-3*line t-t)^3+3*(line t)^3+t^3 ≤ 37 := by
  obtain ⟨u0,u1,u2,u3⟩ := segment ha hb
  unfold line target
  constructor
  · linear_combination (1508117/28094464) * u0 +
      (2831261961/702361600) * u1 +
      (86258626671/17559040000) * u2 +
      (676499827/438976000000) * u3
  · linear_combination (6601551146662893/3511808000000000) * u0 +
      (36620354202760719/3511808000000000) * u1 +
      (33951413459643159/3511808000000000) * u2 +
      (1085770271961333/3511808000000000) * u3

lemma segment_right {x : ℝ} (ha : 126/100 ≤ x) (hb : x ≤ 172/100) :
    (target-3*x-126/100)^3+3*x^3+126/100*x*x ≤ 37 := by
  obtain ⟨u0,u1,u2,u3⟩ := segment ha hb
  unfold target
  linear_combination (1254688302135393/778688000000000) * u0 +
    (250983035223778179/778688000000000) * u1 +
    (336706676437150179/778688000000000) * u2 +
    (105666841515507393/778688000000000) * u3

lemma segment_bottom {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ 126/100) :
    (5039/1000-2*x)*x*x ≤ 4 := by
  obtain ⟨u0,u1,u2,u3⟩ := segment ha hb
  linear_combination (500000/250047) * u0 +
    (500000/83349) * u1 +
    (3333403/1666980) * u2 +
    (2089/5000940) * u3

lemma shift_cube {x y a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ x)
    (hc : x ≤ y) (he : a+b=x+y) :
    x^3+y^3 ≤ a^3+b^3 := by
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ y-a by linarith)) (show 0 ≤ x+y by linarith)
  rw [show b = x+y-a by linarith only [he]]
  linarith only [hh]

lemma tangent_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*x^2*(y-x) ≤ y^3-x^3 :=
  CondensedAnalytic.OperatorIdeals.C1.tangent hx hy

lemma tiny_tail {x t v : ℝ} (hx : 0 ≤ x) (h : 4*x+t ≤ target)
    (hv : v ≤ x^2*t) (hc : v ≤ t^3) (hw : 4 ≤ x^3+v)
    (hm : total ≤ (target-3*x-t)^3+3*x^3+v) : t < 1/2 := by
  have ht : 37 < (target-3*x-t)^3+3*x^3+v :=
    lt_of_lt_of_le (by norm_num [total,g]) hm
  by_contra! hn
  let a := target-3*x-t
  have ha : x ≤ a := by unfold a; linarith only [h]
  have ha' := hx.trans ha
  rcases le_total t (126/100) with hk|hk
  · obtain ⟨u,z⟩ := segment_left hn hk
    have hl : line t ≤ x := (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
      (by linarith only [u,hw,hc])
    have hn' : 0 ≤ line t := by unfold line; linarith only [hk]
    have hx' : a ≤ target-3*line t-t := by unfold a; linarith only [hl]
    have h₁ := tangent_cube ha' (ha'.trans hx')
    have h₂ := tangent_cube hx hn'
    have h₃ := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx ha 2)) (sub_nonneg.mpr hl)
    unfold a at h₁ h₃
    linarith only [ht,hc,z,h₁,h₂,h₃]
  rcases le_total x (126/100) with hy|hy
  · have hb := segment_bottom hx hy
    have hd : a ≤ target-5039/1000 := by
      by_contra! he
      have hh : 2*x+x+t < 5039/1000 := by unfold a at he; linarith only [he]
      have hp : 0 < x := by
        by_contra! hnp
        have hzero := le_antisymm hnp hx
        rw [hzero] at hw hv
        norm_num at hw hv
        linarith
      linarith only [hb,hv,hw,mul_lt_mul_of_pos_right hh (pow_pos hp 2)]
    have h₁ := tangent_cube ha' (ha'.trans hd)
    have h₂ := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx ha 2)) (sub_nonneg.mpr hd)
    have h₃ := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hd)
    unfold a target at h₁ h₂ h₃ ht
    linarith only [ht,hv,hb,h₁,h₂,h₃,pow_le_pow_left₀ hx hy 3]
  · have hu : x ≤ 172/100 := by unfold target at h; linarith only [h,hk]
    have hr := segment_right hy hu
    have hd : a ≤ target-3*x-126/100 := by unfold a; linarith only [hk]
    have h₁ := tangent_cube ha' (ha'.trans hd)
    have h₂ := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx ha 2)) (sub_nonneg.mpr hk)
    have h₃ := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hk)
    unfold a at h₁ h₂
    linarith only [ht,hv,hr,h₁,h₂,h₃]

end CondensedFrontier.Lower
