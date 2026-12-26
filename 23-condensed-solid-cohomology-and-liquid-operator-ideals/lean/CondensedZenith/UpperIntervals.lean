import CondensedZenith.UpperFeedback

noncomputable section
namespace CondensedZenith.Cost
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Scale (JointCut)

set_option maxRecDepth 4500

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N r D : ℝ}
variable [DecidableEq I] [DecidableEq J]

def middle (u : I → ℝ) (s : Finset I) (L : ℝ) := reserve u s L (55/100)

def correction (u : I → ℝ) (s : Finset I) (L : ℝ) (v : J → ℝ) (t : Finset J) (N : ℝ) :=
  inner (middle u s L) (deficit v t N)

def cap (u : I → ℝ) (s : Finset I) (L : ℝ) (v : J → ℝ) (t : Finset J) (N : ℝ) :=
  (middle v t N + 7/8 * correction u s L v t N * (55/100)^6) * (16/3)

def target (e : ℝ) := 3502/1000*(44/100000) - 3087/1000*e

lemma correction_bound (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 88/100000) :
    0 ≤ correction u s L v t N ∧ correction u s L v t N ≤ 44/10000 := by
  have hn := hu.reserve_nn (show (0:ℝ) ≤ 55/100 by norm_num)
  have hy := (bank_bounds hv).1.trans (bank_bounds hv).2
  have hx := hu.reserve_mono (a := 55/100) (b := 1) (by norm_num) (by norm_num)
  rw [hu.reserve_one] at hx
  unfold correction inner middle
  unfold deficit at *
  constructor <;> linarith only [hn,hy,hx,hd]

lemma first_contract (h : Axis v t N) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ z : ℝ, 0 < z →
      reserve v t N z ≤ 600/43*z^3*gap v t N z + outer b (deficit v t N)*z^6) :
    middle v t N ≤ 44924/100000*bank v t N + 39436/1000000*outer b (deficit v t N) := by
  let E := outer b (deficit v t N)
  let F := fun z => reserve v t N z + 43/57*E*z^6
  let g := fun z => 36*z^2*gap v t N z + 43/57*E*(6*z^5)
  have hy := (bank_bounds h).1.trans (bank_bounds h).2
  have hp : 0 ≤ E := by unfold E outer; positivity
  have hn (z : ℝ) (hz : 0 < z) : 0 ≤ F z := by
    have := h.reserve_nn hz.le
    unfold F
    positivity
  have hF (z) : HasDerivAt F (g z) z := by
    convert (reserve_deriv v t N z).add (((hasDerivAt_id' z).pow 6).const_mul (43/57*E)) using 1
    unfold g
    ring
  have hw (z : ℝ) (hz : z ∈ Set.Icc (55/100:ℝ) (3/4)) :=
    ((hF z).pow 50).div ((hasDerivAt_id' z).pow 129)
      (show ((fun x : ℝ => x)^129) z ≠ 0 from pow_ne_zero _ (by linarith only [hz.1]))
  have ht := rise (by norm_num) hw (fun z hz => by
    have hz' : 0 < z := by linarith only [hz.1]
    have hs : 0 ≤ 50*z*g z-129*F z := by
      unfold F g E
      linarith only [hc z hz']
    apply div_nonneg _ (sq_nonneg _)
    simp only [Pi.pow_apply]
    norm_num
    have := hn z hz'
    linarith only [mul_nonneg hs (show 0 ≤ F z^49*z^128 by positivity)])
  simp only [Pi.div_apply,Pi.pow_apply] at ht
  have hh := hn (3/4) (by norm_num)
  have he : F (55/100) ≤ 44924/100000 * F (3/4) := by
    apply le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (3/4)^129 by norm_num)
    rw [mul_pow]
    have hh' := (div_le_div_iff₀ (by norm_num) (by norm_num)).mp ht
    exact hh'.trans (by rw [mul_right_comm _ _ ((3/4:ℝ)^129)]
                        rw [mul_comm (F (3/4)^50)]
                        exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hh _))
  unfold F at he
  unfold middle bank
  change _ ≤ _ + 39436/1000000*E
  linarith only [hp,he]

lemma either_direction (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 88/100000)
    (h : ∀ r, 0 < r → JointCut u s L v t N r 0)
    (k : ∀ r, 0 < r → JointCut v t N u s L r 0) :
    cap u s L v t N ≤ target (spent u s L) ∨ cap v t N u s L ≤ target (spent v t N) := by
  have hx := first_contract hv (bank_bounds hu).1
    (fun r hr => first_estimate hu hv hd hr (h r hr))
  have hy := first_contract hu (bank_bounds hv).1
    (fun r hr => first_estimate hv hu (by rw [add_comm]; exact hd) hr (k r hr))
  have ha := bank_bounds hu
  have hb := bank_bounds hv
  by_contra! he
  unfold cap correction inner target spent at he
  unfold outer at hx hy
  linarith only [he.1,he.2,hx,hy,ha.1,ha.2,hb.1,hb.2,hd]

lemma second_contract (h : Axis v t N) {E : ℝ} (hp : 0 ≤ E)
    (hc : ∀ z : ℝ, 0 < z → reserve v t N z ≤ 90/7*z^3*gap v t N z + E*z^6)
    (hr : 0 < r) (hr' : r ≤ 55/100) :
    (reserve v t N r+7/8*E*r^6)^5 ≤
      ((middle v t N+7/8*E*(55/100)^6)*(16/3))^5*r^14 := by
  let F := fun z => reserve v t N z+7/8*E*z^6
  let g := fun z => 36*z^2*gap v t N z+7/8*E*(6*z^5)
  have hF (z) : HasDerivAt F (g z) z := by
    convert (reserve_deriv v t N z).add (((hasDerivAt_id' z).pow 6).const_mul (7/8*E)) using 1
    unfold g
    ring
  have hw (z) (hz : z ∈ Set.Icc r (55/100)) :=
    ((hF z).pow 5).div ((hasDerivAt_id' z).pow 14)
      (show ((fun x : ℝ => x)^14) z ≠ 0 from pow_ne_zero _ (hr.trans_le hz.1).ne')
  have ht := rise hr' hw (fun z hz => by
    have hz' := hr.trans hz.1
    have hs : 0 ≤ 5*z*g z-14*F z := by
      unfold F g
      linarith only [hc z hz']
    apply div_nonneg _ (sq_nonneg _)
    simp only [Pi.pow_apply]
    norm_num
    linarith only [mul_nonneg hs (show 0 ≤ F z^4*z^13 by positivity)])
  simp only [Pi.div_apply,Pi.pow_apply] at ht
  apply (div_le_iff₀ (by positivity : 0 < r^14)).mp
  refine ht.trans ((div_le_iff₀ (by norm_num)).mpr ?_)
  have hs : 0 ≤ F (55/100) := by
    have hn := h.reserve_nn (show (0:ℝ) ≤ 55/100 by norm_num)
    unfold F
    positivity
  change F _ ^ 5 ≤ (F (55/100) * (16/3))^5 * (55/100)^14
  rw [mul_pow,mul_assoc]
  exact le_mul_of_one_le_right (pow_nonneg hs 5) (by norm_num)

end CondensedZenith.Cost
