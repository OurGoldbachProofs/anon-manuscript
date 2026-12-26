import CondensedCrown.UpperMean

noncomputable section
namespace CondensedCrown.Cut
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price
open CondensedApex.Scale (JointCut)
open CondensedZenith.Cost (deficit middle second_contract)

set_option maxRecDepth 420

variable {I J : Type} {u : I → ℝ} {v : J → ℝ} {s : Finset I} {t : Finset J}
  {L N r D : ℝ}
variable [DecidableEq I] [DecidableEq J]


def correction (u : I → ℝ) (s : Finset I) (L : ℝ) (v : J → ℝ) (t : Finset J) (N : ℝ) :=
  inner (middle u s L) (deficit v t N)

def cap (u : I → ℝ) (s : Finset I) (L : ℝ) (v : J → ℝ) (t : Finset J) (N : ℝ) :=
  (middle v t N + 7/8 * correction u s L v t N * (55/100)^6) * (16/3)

lemma first_contract (h : Axis v t N) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ z : ℝ, 0 < z →
      reserve v t N z ≤ 72/5*z^3*gap v t N z + outer b (deficit v t N)*z^6) :
    middle v t N ≤ 39191/100000*fund v t N + 53612/1000000*outer b (deficit v t N) := by
  let E := outer b (deficit v t N)
  let F := fun z => reserve v t N z + 5/7*E*z^6
  let g := fun z => 36*z^2*gap v t N z + 5/7*E*(6*z^5)
  have hy := (fund_bounds h).1.trans (fund_bounds h).2
  have hp : 0 ≤ E := by unfold E outer; positivity
  have hn (z : ℝ) (hz : 0 < z) : 0 ≤ F z := by
    have := h.reserve_nn hz.le
    unfold F
    positivity
  have hF (z) : HasDerivAt F (g z) z := by
    convert (reserve_deriv v t N z).add (((hasDerivAt_id' z).pow 6).const_mul (5/7*E)) using 1
    unfold g
    ring
  have hw (z : ℝ) (hz : z ∈ Set.Icc (55/100:ℝ) (4/5)) :=
    ((hF z).pow 2).div ((hasDerivAt_id' z).pow 5)
      (show ((fun x : ℝ => x)^5) z ≠ 0 from pow_ne_zero _ (by linarith only [hz.1]))
  have ht := rise (by norm_num) hw (fun z hz => by
    have hz' : 0 < z := by linarith only [hz.1]
    have hs : 0 ≤ 2*z*g z-5*F z := by
      unfold F g E
      linarith only [hc z hz']
    apply div_nonneg _ (sq_nonneg _)
    simp only [Pi.pow_apply]
    norm_num
    have := hn z hz'
    linarith only [mul_nonneg hs (show 0 ≤ F z^1*z^4 by positivity)])
  simp only [Pi.div_apply,Pi.pow_apply] at ht
  have hh := hn (4/5) (by norm_num)
  have he : F (55/100) ≤ 39191/100000 * F (4/5) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (4/5)^5 by norm_num)
    rw [mul_pow]
    have hh' := (div_le_div_iff₀ (by norm_num) (by norm_num)).mp ht
    exact hh'.trans (by rw [mul_right_comm _ _ ((4/5:ℝ)^5)]
                        rw [mul_comm (F (4/5)^2)]
                        exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hh _))
  unfold F at he
  unfold middle fund
  change _ ≤ _ + 53612/1000000*E
  linarith only [hp,he]


def extra (u : I → ℝ) (s : Finset I) (L : ℝ) := deficit u s L - middle u s L

def target (e D : ℝ) := 3416/1000*(1189/2000000) - 2717/1000*e - D/5

lemma extra_bounds (h : Axis u s L) : 0 ≤ extra u s L ∧ extra u s L ≤ deficit u s L := by
  have hn := h.reserve_mono (show (0:ℝ) ≤ 55/100 by norm_num) (show (55:ℝ)/100 ≤ 1 by norm_num)
  rw [h.reserve_one] at hn
  exact ⟨sub_nonneg.mpr hn,sub_le_self _ (h.reserve_nn (by norm_num))⟩

lemma correction_bound (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 1189/1000000)
    (k : ∀ r, 0 < r → JointCut v t N u s L r 0) :
    0 ≤ correction u s L v t N ∧ correction u s L v t N ≤ 27/10000 := by
  have hy := first_contract hu (fund_bounds hv).1
    (fun r hr => first_estimate hv hu (by rw [add_comm]; exact hd) hr (k r hr))
  unfold correction inner
  have hn : 0 ≤ middle u s L := hu.reserve_nn (by norm_num)
  have ha := fund_bounds hu
  have hb := fund_bounds hv
  unfold outer at hy
  constructor <;> linarith only [hy,hn,ha.1,ha.2,hb.1,hb.2,hd]

lemma either_direction (hu : Axis u s L) (hv : Axis v t N)
    (hd : deficit u s L+deficit v t N ≤ 1189/1000000)
    (h : ∀ r, 0 < r → JointCut u s L v t N r 0)
    (k : ∀ r, 0 < r → JointCut v t N u s L r 0) :
    cap u s L v t N ≤ target (spent u s L) (extra v t N) ∨
    cap v t N u s L ≤ target (spent v t N) (extra u s L) := by
  have hx := first_contract hv (fund_bounds hu).1
    (fun r hr => first_estimate hu hv hd hr (h r hr))
  have hy := first_contract hu (fund_bounds hv).1
    (fun r hr => first_estimate hv hu (by rw [add_comm]; exact hd) hr (k r hr))
  have ha := fund_bounds hu
  have hb := fund_bounds hv
  by_contra! he
  unfold cap correction inner target spent extra at he
  unfold outer at hx hy
  linarith only [he.1,he.2,hx,hy,ha.1,ha.2,hb.1,hb.2,hd]

end CondensedCrown.Cut
