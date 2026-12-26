import CondensedApex.UpperScale

noncomputable section

namespace CondensedApex.Scale
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

set_option maxRecDepth 4000

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N r : ℝ}

variable [DecidableEq I] [DecidableEq J]

def JointCut (u : I → ℝ) (s : Finset I) (L : ℝ)
    (v : J → ℝ) (t : Finset J) (N r D : ℝ) :=
  ∀ z : ℝ, 0 < z → 1 ≤ cost v t N (large v t N r) - D +
    cost u s L (large u s L z) * root (load v t N (small v t N r)/load v t N t) +
    potential (height u s (small u s L z)) * potential (height v t (small v t N r))

/-- The second cut remains available after a gain on the first one. -/
lemma flux (hu : Axis u s L) (hv : Axis v t N)
    (hd : 1-load u s L s+(1-load v t N t) ≤ 24/100000)
    (hr : 0 < r) {D : ℝ} (hc : JointCut u s L v t N r D)
    (h : 0 ≤ D) (hg : 0 ≤ gap v t N r - r*D) :
    reserve v t N r ≤ 180/13*r^3*gap v t N r +
      reserveCost (load u s L s) (load v t N t)*r^6 - 24/5*r^4*D := by
  have hx := hu.reserve_nn zero_le_one
  have hy := hv.reserve_nn zero_le_one
  rw [hu.reserve_one] at hx
  rw [hv.reserve_one] at hy
  have ht := height_nn v t (small v t N r)
  have hp : 0 < load v t N t := by
    have := hv.rate
    have := hv.length
    have := hv.pos
    unfold load
    positivity
  have hm : 0 ≤ load v t N (small v t N r) := by
    have := hv.rate
    have := mass_nn hv.nn (small v t N r)
    unfold load
    positivity
  have ha : 9*(3/4:ℝ)^4*(624/1000) ≤ spanFee u s L (3/4) := by
    have he := hu.reserve_mono (a := 3/4) (b := 1) (by norm_num) (by norm_num)
    rw [hu.reserve_one] at he
    rw [hu.span_eq]
    linarith only [he,hd,hy,hu.gap_nn (show (0:ℝ) ≤ 3/4 by norm_num)]
  have hh := hv.tail_size hr.le
  have hB : reserve v t N r - 9*r^4*D = 9*r^3*(gap v t N r-r*D) +
      2*r^3*height v t (small v t N r)-load v t N (small v t N r)-r^6 := by
    rw [hv.reserve_eq]
    ring
  have hQ : gap v t N r-r*D = (cost v t N (large v t N r)-D)*r+
      2/3*height v t (small v t N r)+r^3/3-r := by rw [hv.gap_eq]; ring
  have hstep := hu.mean_cut (A := 3*r^3*(gap v t N r-r*D))
    (B := r^3*(2*height v t (small v t N r)+r^3))
    (r := 3/4) (by norm_num)
    (fun z hz _ => tangent_pair (hu.cost_nn (large u s L z))
      (height_nn ..) ht hm hp (by linarith only [hy]) hr hz (hu.gap_nn hz.le) hg
      hB (hu.gap_eq z) hQ (hc z hz))
  have hle := hu.reserve_mono (a := 3/4) (b := 1) (by norm_num) (by norm_num)
  rw [hu.reserve_one] at hle
  have hs := hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity)))
  have he : (reserve v t N r-9*r^3*gap v t N r-
      (1-load v t N t)*(2*r^3*height v t (small v t N r)-r^6))*spanFee u s L (3/4) ≤
      9*(3*r^3*gap v t N r)*(3/4)^4+
      r^3*(2*height v t (small v t N r)+r^3)*(1-load u s L s)-
      9*(3*r^4*D)*(3/4)^4 := by linarith only [hs]
  let A := reserve v t N r-9*r^3*gap v t N r-
    (1-load v t N t)*(2*r^3*height v t (small v t N r)-r^6)
  have he' : A*(9*(3/4)^4*(624/1000)) ≤
      9*(3*r^3*(gap v t N r-r*D))*(3/4)^4+
      r^3*(2*height v t (small v t N r)+r^3)*(1-load u s L s) := by
    rcases le_total 0 A with hA|hA
    · refine (mul_le_mul_of_nonneg_left ha hA).trans ?_
      unfold A
      linarith only [he]
    exact (mul_nonpos_of_nonpos_of_nonneg hA (by norm_num)).trans (by positivity)
  unfold A at he'
  unfold reserveCost
  have hq := hv.gap_nn hr.le
  linarith only [he',mul_le_mul_of_nonneg_left hh (show 0 ≤ (1-load u s L s)*r^3 by positivity),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (1-load v t N t)*r^3 by positivity),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ gap v t N r*r^3 by positivity),
    show 0 ≤ D*r^4 by positivity,show 0 ≤ r^3*gap v t N r by positivity,
    show 0 ≤ gap v t N r*r^3*(1-load u s L s) by positivity,
    show 0 ≤ r^6*(1-load u s L s) by positivity]

end CondensedApex.Scale
