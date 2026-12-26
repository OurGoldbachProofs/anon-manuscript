import CondensedFrontier.PriceTransport

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N r : ℝ}

def Coupled (u : I → ℝ) (s : Finset I) (L : ℝ) (v : J → ℝ) (t : Finset J) (N : ℝ) :=
  ∀ r z : ℝ, 0 < r → 0 < z →
    1 ≤ cost v t N (large v t N r) +
      cost u s L (large u s L z) * root (load v t N (small v t N r)/load v t N t) +
      potential (height u s (small u s L z)) * potential (height v t (small v t N r))

lemma tangent_mass {M Y : ℝ} (hr : 0 < r) (hm : 0 ≤ M) (hy : 0 < Y) :
    3*Y*r^4*root (M/Y) ≤ M+2*Y*r^6 := by
  have hc := root_nn (div_nonneg hm hy.le)
  have he := root_cube (div_nonneg hm hy.le)
  rw [eq_div_iff hy.ne'] at he
  linarith only [he,mul_nonneg (show 0 ≤ Y*(root (M/Y)+2*r^2) by positivity)
    (sq_nonneg (root (M/Y)-r^2))]

lemma tangent_pair {z P Q S T M Y F G B : ℝ} (hp : 0 ≤ P) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hm : 0 ≤ M) (hy : 0 < Y) (hy' : Y ≤ 1) (hr : 0 < r) (hz : 0 < z)
    (hf : 0 ≤ F) (hg : 0 ≤ G)
    (hb : B = 9*r^3*G + 2*r^3*T-M-r^6)
    (he : F = P*z+2/3*S+z^3/3-z) (he' : G = Q*r+2/3*T+r^3/3-r)
    (hk : 1 ≤ Q+P*root (M/Y) + potential S * potential T) :
    (B-9*r^3*G-(1-Y)*(2*r^3*T-r^6))*z*P ≤
    3*r^3*G*z+r^3*(2*T+r^3)*F := by
  have hst := mul_le_mul (potential_tangent hz.le hs) (potential_tangent hr.le ht)
    (mul_nonneg (by positivity) (potential_nn _)) (by positivity)
  have hm' := tangent_mass hr hm hy
  linarith only [
    mul_le_mul_of_nonneg_left hst (show 0 ≤ Y*r^3 by positivity),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ 9*Y*r^4*z by positivity),
    mul_le_mul_of_nonneg_left hm' (show 0 ≤ 3*P*z by positivity),
    congrArg (fun x => x*(3*Y*r^3*(2*T+r^3))) he,
    congrArg (fun x => x*(9*Y*r^3*z)) he',
    congrArg (fun x => x*z*P) hb,
    mul_le_mul_of_nonneg_right hy' (show 0 ≤ 3*r^3*G*z+r^3*(2*T+r^3)*F by positivity)]

lemma mean_ceiling {X Y A B F T : ℝ} (hr : 0 < r) (hf : 0 ≤ F) (ht : 0 ≤ T)
    (hx : 0 ≤ 1-X) (hy : 0 ≤ 1-Y) (hd : (1-X)+(1-Y) ≤ 21/100000)
    (ha : 9*(3/4:ℝ)^4*(624/1000) ≤ A)
    (hs : T ≤ 1155/1000*r^3+33/2*F)
    (he : (B-9*r^3*F-(1-Y)*(2*r^3*T-r^6))*A ≤
      9*(3*r^3*F)*(3/4)^4+r^3*(2*T+r^3)*(1-X)) :
    B ≤ 180/13*r^3*F+(187/100*(1-X)+131/100*(1-Y))*r^6 := by
  let C := B-9*r^3*F-(1-Y)*(2*r^3*T-r^6)
  have hc : C*(9*(3/4)^4*(624/1000)) ≤
      9*(3*r^3*F)*(3/4)^4+r^3*(2*T+r^3)*(1-X) := by
    rcases le_total 0 C with hp|hp
    · exact (mul_le_mul_of_nonneg_left ha hp).trans he
    exact (mul_nonpos_of_nonpos_of_nonneg hp (by norm_num)).trans (by positivity)
  unfold C at hc
  linarith only [hc,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (1-X)*r^3 by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (1-Y)*r^3 by positivity),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ F*r^3 by positivity),
    show 0 ≤ F*r^3 by positivity,show 0 ≤ F*r^3*(1-X) by positivity,
    show 0 ≤ r^6*(1-X) by positivity]

variable [DecidableEq I] [DecidableEq J]

lemma propagation (hu : Axis u s L) (hv : Axis v t N) (hc : Coupled u s L v t N)
    (hd : 1-load u s L s+(1-load v t N t) ≤ 21/100000)
    (hr : 0 < r) (hr' : r ≤ 1) :
    reserve v t N r ^ 5 ≤ (422/1000000)^5*r^13 := by
  have hx := hu.reserve_nn zero_le_one
  have hy := hv.reserve_nn zero_le_one
  rw [hu.reserve_one] at hx
  rw [hv.reserve_one] at hy
  apply hv.transport (187/100*(1-load u s L s)+131/100*(1-load v t N t))
    (by positivity) _ (by linarith only [hd,hx]) hr hr'
  intro w hw
  have hf := hv.gap_nn hw.le
  have ht := height_nn v t (small v t N w)
  have hp : 0 < load v t N t := by
    have := hv.rate
    have := hv.length
    have := hv.pos
    unfold load
    positivity
  have hm : 0 ≤ load v t N (small v t N w) := by
    have := hv.rate
    have := mass_nn hv.nn (small v t N w)
    unfold load
    positivity
  apply mean_ceiling hw hf ht hx hy hd
    (hu.mean_lower (by linarith only [hy,hd])) (hv.tail_size hw.le)
  have hstep := hu.mean_cut (A := 3*w^3*gap v t N w)
    (B := w^3*(2*height v t (small v t N w)+w^3))
    (r := 3/4) (by norm_num)
    (fun z hz _ => tangent_pair (hu.cost_nn (large u s L z))
      (height_nn ..) ht hm hp (by linarith only [hy]) hw hz (hu.gap_nn hz.le) hf
      (hv.reserve_eq w) (hu.gap_eq z) (hv.gap_eq w) (hc w z hw hz))
  have hle := hu.reserve_mono (a := 3/4) (b := 1) (by norm_num) (by norm_num)
  rw [hu.reserve_one] at hle
  exact hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity)))

end CondensedFrontier.Price
