import CondensedFrontier.PriceCharge

noncomputable section

namespace CondensedFrontier.Price
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxRecDepth 4000

variable {I J E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : I → ℝ} {v : J → ℝ} {s p : Finset I} {t l : Finset J}
  {φ : I → E →L[ℝ] ℝ} {z : J → G} {M : I → J → ℝ}

variable {a b m H r R N w : ℝ}

lemma residual_root {g U X : ℝ} (hU : 0 < U) (hX : 0 ≤ X) (hX' : X ≤ U)
    (hg : 0 < g) (hg' : g ≤ 5/16) (hR : R ≤ X/U) :
    root (U-g*X) ≤ root U * (1-saving g R*(X/U)) := by
  let q := g*(X/U)
  have hq : 0 ≤ q := mul_nonneg hg.le (div_nonneg hX hU.le)
  have hq' : q ≤ 1 := (mul_le_of_le_one_right hg.le ((div_le_one hU).mpr hX')).trans
    (by linarith only [hg'])
  have ha := pow_le_one₀ hq hq' (n := 2)
  have hb := pow_le_one₀ hq hq' (n := 3)
  have hp : 0 ≤ 1-q/3-q^2/9 := by linarith only [ha,hq']
  have hl : 1-q/3-q^2/9 ≤ 1-saving g R*(X/U) := by
    have hh := mul_le_mul_of_nonneg_left hR (show 0 ≤ g^2*(X/U) by positivity)
    unfold q saving
    linarith only [hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (root_nn hU.le))
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (mul_nonneg (root_nn hU.le) hp)
  rw [root_cube (by linarith only [mul_le_mul_of_nonneg_right hg' hX,hX',hU] : 0 ≤ U-g*X),
    mul_pow,root_cube hU.le]
  have he : U*q = g*X := by unfold q; field_simp
  have hw : 0 ≤ 135-q^3-9*q^2 := by linarith only [ha,hb]
  linarith only [he,mul_nonneg (show 0 ≤ U*q^3 by positivity) hw]

lemma residual_sum (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : 0 < mass u s) (hp : p ⊆ s) (hR : R ≤ mass u p / mass u s)
    (hw : w ≤ 3/4) (N : ℝ) :
    let X := mass u p / mass u s
    let U := mass u s
    let z := large v t N w
    let e := large v t N (3/4)
    (∑ j ∈ z, root (v j)*root (U-gain (activityFlag v t N j)*mass u p)) ≤
      root U * pay v z * (1-saving (5/16) R*X) + root U * pay v e * (diff R*X) := by
  dsimp only
  have hle : mass u p ≤ mass u s := sum_le_sum_of_subset_of_nonneg hp (fun i _ _ => hu i)
  have hh : large v t N (3/4) = (large v t N w).filter (fun j => 3/4 < rad v t N j) := by
    ext j
    simp only [large,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,hw.trans_lt h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [hh,pay,pay,sum_filter,mul_sum,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hg := gain_bounds (activityFlag v t N j)
  have he := mul_le_mul_of_nonneg_left
    (residual_root hs (mass_nn hu p) hle hg.1 hg.2 hR) (root_nn (hv j))
  simp only [activityFlag,gain,diff,decide_eq_true_eq] at he ⊢
  split_ifs at he ⊢ <;> linarith only [he]

variable [DecidableEq I] [DecidableEq J]

lemma quote (hu : Axis u s (rate v t)) (hv : Axis v t (rate u s))
    (hd : 1-load v t (rate u s) t ≤ 21/100000)
    (hbal : (1-delta)*density v t ≤ density u s)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hz : ∀ j, ‖z j‖ ≤ v j) (hM : ∀ i j, |M i j| ≤ u i)
    (B : Band a b m H r R) (k : ℕ) (hp : p ⊆ s) (hc : p.card = 7*k)
    (hR : R ≤ mass u p / mass u s)
    (hm : 7*k*m^2*mass u s^2 ≤ total u s^2*mass u p) (hw : w ≤ 3/4) :
    let Z := saving (5/16) R * (mass u p / mass u s)
    let l := large v t (rate u s) w
    Fits (block φ M z s l)
      (((1-Z)*cost v t (rate u s) l + Z*(1-H))*limit u s v t) := by
  let X := mass u p/mass u s
  let Q := limit u s v t
  have hg : 0 ≤ X := div_nonneg (mass_nn hu.nn p) hu.pos.le
  have hq : 0 ≤ Q := (limit_gt hu.nn hv.nn hu.pos hv.pos).le
  have ht := utilization_nn hv.nn t (rate u s)
  have ha := charge_atoms B hu.nn hv.nn hu.pos hv.pos ht hbal hm
  have hr := residual_sum hu.nn hv.nn hu.pos hp hR (t := t) hw (rate u s)
  have he := used_mass hv.nn hv.pos (large_sub (u := v) (L := rate u s) (s := t) w) (rate u s)
  have hh := pack_all hu.nn hv.nn hφ hz hM k hc hp (mul_nonneg hv.pos.le ht) he
  refine hh.mono ((add_le_add ha hr).trans ?_)
  rw [← cost_rate hu.length hv.length hu.pos,← cost_rate hu.length hv.length hu.pos]
  have hs := mul_le_mul_of_nonneg_right (shared B hv hd) (mul_nonneg hg hq)
  unfold X Q at hs
  linarith only [hs]

end CondensedFrontier.Price
