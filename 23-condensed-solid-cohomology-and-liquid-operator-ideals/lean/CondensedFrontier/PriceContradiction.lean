import CondensedFrontier.PriceResidual

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}

lemma inconsistent {a b m H r R Z : ℝ} (B : Band a b m H r R)
    (hup : Z^5 ≤ (422/1000000)^5*r^13)
    (hlo : saving (5/16) R*R*(9*H-6*r^2)*r^4 ≤ (1+3*(saving (5/16) R*R))*Z) :
    False := by
  have hr := B.scale
  have h₀ := mul_pos (saving_pos B.rpos.le) B.rpos
  have hs := B.gpos
  have h₁ := pow_le_pow_left₀ (mul_nonneg (mul_nonneg h₀.le hs.le) (pow_nonneg hr.le 4)) hlo 5
  have h₂ := mul_le_mul_of_nonneg_left hup (show 0 ≤ (1+3*(saving (5/16) R*R))^5 by positivity)
  have h₃ := mul_lt_mul_of_pos_right B.deficit (pow_pos hr 13)
  rw [mul_pow,mul_pow] at h₁
  linarith only [h₁,h₂,h₃]

variable [DecidableEq I] [DecidableEq J]

theorem forced (hu : Axis u s (rate v t)) (hv : Axis v t (rate u s))
    (hc : Coupled u s (rate v t) v t (rate u s))
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (miss : ∀ l ⊆ t, ∀ q : ℝ, Fits (block φ M z s l) (q*limit u s v t) →
      1 ≤ q + potential (height v t (t \ l))) : False := by
  obtain ⟨hd,hb,hbal⟩ := axis_defects hu hv
  have hx := hu.reserve_nn zero_le_one
  have hy := hv.reserve_nn zero_le_one
  rw [hu.reserve_one] at hx
  rw [hv.reserve_one] at hy
  obtain ⟨k,p,a,b,m,H,r,R,_,hp,hc',B,hR,hm⟩ := buy hu (by linarith only [hd,hy]) hb
  have hcap := propagation hu hv hc hd B.scale (B.small.trans (by norm_num))
  let Z := saving (5/16) R * (mass u p / mass u s)
  let z₀ := saving (5/16) R * R
  have hv₀ : 0 < z₀ := mul_pos (saving_pos B.rpos.le) B.rpos
  have hv' : z₀ ≤ Z := mul_le_mul_of_nonneg_left hR (saving_pos B.rpos.le).le
  apply inconsistent B hcap
  refine hv.vote_floor hv₀ hv' B.scale ?_
  intro w hw hw'
  have he := quote hu hv (by linarith only [hd,hx]) hbal hφ hz hM B k hp hc' hR hm
    (hw'.le.trans B.small)
  have hj := miss (large v t (rate u s) w) (large_sub _) _ he
  rw [rem_large] at hj
  rw [hv.gap_eq]
  unfold Z
  linarith only [mul_le_mul_of_nonneg_left hj hw.le,
    potential_tangent hw.le (height_nn v t (small v t (rate u s) w))]

end CondensedFrontier.Price
