import CondensedApex.LowerTransport

/-! A common tail window for a range of total prices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedApex.Lower
open CondensedFrontier.Lower

def ceiling : ℝ := 81068/10000

lemma margin {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ target) :
    (ceiling-l)^3 ≤ (target-l)^3 + 1/50 := by
  have ha : 0 ≤ ceiling-l := by unfold target at hu; unfold ceiling; linarith
  have ht := tangent_cube ha (sub_nonneg.mpr hu)
  have hp := pow_le_pow_left₀ ha (sub_le_self ceiling hl) 2
  unfold target ceiling at ht hp ⊢
  linarith only [ht,hp]

lemma reserve_cube {x a l : ℝ} (hh : 0 ≤ a) (hy : a ≤ x)
    (hx : x ≤ ceiling-3*x-l) (h : 0 ≤ 3*a+l) (hl : 3*a+l ≤ target) :
    (ceiling-3*x-l)^3+3*x^3 ≤ (target-3*a-l)^3+3*a^3+1/50 := by
  have hp := hh.trans hy
  have h₁ := tangent_cube (hp.trans hx)
    (show 0 ≤ ceiling-(3*a+l) by linarith only [hp,hx,hy])
  have h₂ := tangent_cube hp hh
  have h₃ := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp hx 2)) (sub_nonneg.mpr hy)
  linarith only [h₁,h₂,h₃,margin h hl]

/-- The last coordinate may be charged using the quadratic moment of the tail. -/
lemma reserve_end {x t l v : ℝ} (hx : 0 ≤ x) (ht : 4*x+t ≤ ceiling)
    (hl : 0 ≤ l) (hl' : l ≤ target) (hd : l ≤ 3*x+t) (hv : v ≤ x^2*t) :
    (ceiling-3*x-t)^3+3*x^3+v ≤ (target-l)^3+x^2*l+1/50 := by
  have ha : x ≤ ceiling-3*x-t := by linarith only [ht]
  have h₁ := tangent_cube (hx.trans ha)
    (show 0 ≤ ceiling-l by linarith only [hx,ha,hd])
  have h₂ := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx ha 2)) (sub_nonneg.mpr hd)
  have h₃ := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hd)
  linarith only [margin hl hl',hv,h₁,h₂,h₃]

theorem tail_window {x t v : ℝ} (hx : 0 ≤ x) (ht : 4*x+t ≤ ceiling)
    (hv : v ≤ x^2*t) (hc : v ≤ t^3) (hw : 4 ≤ x^3+v)
    (hm : 371/10 ≤ (ceiling-3*x-t)^3 + 3*x^3 + v) : t < 1/2 := by
  by_contra! hn
  rcases le_total t (126/100) with hk|hk
  · obtain ⟨u,z⟩ := segment_left hn hk
    have hl : line t ≤ x := (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
      (by linarith only [u,hw,hc])
    have hh : 0 ≤ line t := by unfold line; linarith only [hk]
    have hu : 3*line t+t ≤ target := by unfold line target; linarith only [hn]
    have hp := reserve_cube hh hl (show x ≤ ceiling-3*x-t by linarith only [ht])
      (by linarith only [hh,hn]) hu
    linarith only [hp,hc,z,hm]
  rcases le_total (126/100) x with hy|hy
  · have hu : x ≤ 172/100 := by unfold ceiling at ht; linarith only [ht,hk]
    have h₁ := segment_right hy hu
    have h₂ := reserve_end hx ht (l := 3*x+126/100) (by linarith only [hx])
      (by unfold target; linarith only [hu]) (by linarith only [hk]) hv
    linarith only [h₁,h₂,hm]
  · have h₁ := segment_bottom hx hy
    have hl : 5039/1000 ≤ 3*x+t := by
      by_contra! he
      have hp : 0 < x := by
        by_contra! hnp
        rw [le_antisymm hnp hx] at hw hv
        norm_num at hw hv
        linarith
      linarith only [h₁,hv,hw,mul_lt_mul_of_pos_right he (pow_pos hp 2)]
    have h₂ := reserve_end hx ht (by norm_num) (by norm_num [target]) hl hv
    unfold target at h₂
    linarith only [h₂,hm,pow_le_pow_left₀ hx hy 2]

lemma absorb_charge {t e : ℝ} (ht : 0 ≤ t) (hu : t < 1/2)
    (hm : e ≤ t^3) : cutoff-t ≤ CondensedAnalytic.LiquidTheory.Price.root (1-e/4)*cutoff := by
  have hz : 0 ≤ 1-e/4 := by linarith only [hm,pow_le_pow_left₀ ht hu.le 3]
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  rw [mul_pow,CondensedAnalytic.LiquidTheory.Price.root_cube hz]
  unfold cutoff
  linarith only [ht,hm,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu.le 2) ht,
    mul_le_mul_of_nonneg_right hu.le ht]

end CondensedApex.Lower
