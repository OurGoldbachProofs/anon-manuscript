import CondensedDeep.UpperSecant

/-! Stability on each suffix by a local change of multiplier. -/
noncomputable section

namespace CondensedDeep
open CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {P Q a L : ℝ}

def discount : ℝ := 999996/1000000
def target := K*discount
def rateAt (P U : ℝ) := target * potential P / root U

lemma target_pos : 0 < target :=
  mul_pos (root_pos (by norm_num : (0:ℝ) < 27/16)) (by norm_num [discount])

lemma target_cube : target^3 = 27/16*discount^3 := by
  rw [target,mul_pow,K,root_cube (by norm_num)]

lemma rate_positive (hp : 0 < P) (hu : 0 < a) : 0 < rateAt P a :=
  div_pos (mul_pos target_pos (pow_pos (root_pos hp) _)) (root_pos hu)

lemma rate_cube (hp : 0 ≤ P) (hu : 0 < a) :
    rateAt P a ^ 3 = 27/16*discount^3*P^2/a := by
  rw [rateAt,div_pow,mul_pow,target_cube,potential_cube hp,root_cube hu.le]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I}
variable {U V T : ℝ}

structure Profile (u : I → ℝ) (s : Finset I) (L P U : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  pos : 0 < L
  positive : 0 < P
  active : 0 < U
  length : total u s = P
  weight : mass u s = U
  bad : Bad u s L 0
  lower : 27/16*discount^6*P^2 ≤ L^3*U
  upper : L^3*U ≤ 27/16*P^2
  small : U ≤ 74/10000*P^2

lemma make_profile (hu : ∀ i, 0 ≤ u i) (hp : 0 < P) (hu' : 0 < U) (hl : 0 < L)
    (hlength : total u s = P) (hmass : mass u s = U) (hh : Bad u s L 0)
    (hs : U ≤ 74/10000*P^2)
    (hlo : 27/16*discount^6*P^2 ≤ L^3*U) : Profile u s L P U := by
  have hm : 0 < mass u s := hmass.symm ▸ hu'
  have hd := bad_defect hu hm hl hh
  rw [hlength,hmass] at hd
  refine ⟨hu,hl,hp,hu',hlength,hmass,hh,hlo,?_,hs⟩
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith only [hd,sq_nonneg U]

lemma Profile.atom (h : Profile u s L P U) {i : I} (hi : i ∈ s) :
    Real.sqrt (u i) * P ≤ 2001/1000*U := by
  let Q := total u (s.erase i)
  have ha := positive_of_bad h.nonneg h.pos h.bad i hi
  have hp := h.positive
  have hl := h.pos
  have hq : 0 ≤ Q := total_nn _ _
  have he : P = Real.sqrt (u i) + Q := h.length.symm.trans (add_sum_erase s _ hi).symm
  have hb := h.bad {i} (singleton_subset_iff.mpr hi) (by simp)
  rw [zero_add,pay,sum_singleton,sdiff_singleton_eq_erase,credit,h.length] at hb
  have hs : 2*L*Real.sqrt (u i) ≤ 3 * root P * root (u i) := by
    change L*(potential P - potential Q) < root (u i) at hb
    linarith only [mul_le_mul_of_nonneg_left (concave_step hp.le hq) hl.le,
      mul_lt_mul_of_pos_left hb (root_pos hp),congrArg (fun z => L*z) he]
  have hz := pow_le_pow_left₀ (by positivity : 0 ≤ 2*L*Real.sqrt (u i)) hs 3
  rw [mul_pow,mul_pow,mul_pow,mul_pow,root_cube hp.le,root_cube ha.le,
    pow_succ (Real.sqrt (u i)) 2,Real.sq_sqrt ha.le] at hz
  have hx : 8 * L^3*Real.sqrt (u i) ≤ 27*P :=
    le_of_mul_le_mul_right (by linarith only [hz]) ha
  have hw := mul_le_mul_of_nonneg_right h.lower (Real.sqrt_nonneg (u i))
  unfold discount at hw
  apply le_of_mul_le_mul_right _ hp
  linarith only [hw,mul_le_mul_of_nonneg_right hx h.active.le,mul_pos hp h.active]

def premium (P T x : ℝ) := 27/16*(280/100000)*P*max (min x T-(T-13/1000*P)) 0

lemma premium_step (hp : 0 < P) (ht : T ≤ P) (hq : 0 ≤ Q)
    (ha : 0 ≤ a) (hl : 0 < L) (hs : Real.sqrt a ≤ 150/10000*P)
    (hslope : L^3*Real.sqrt a ≤ 27/16*(2*T-20/100*P)) :
    4*L^3*a + premium P T (Real.sqrt a+Q) - premium P T Q ≤
      3*L^4*(potential (Real.sqrt a+Q)-potential Q)*(root a)^2 +
        27/16*((Real.sqrt a+Q)^2-Q^2) := by
  by_cases hw : premium P T (Real.sqrt a+Q) ≤ premium P T Q
  · linarith only [hw,slice hl.le ha hq (rfl : Real.sqrt a+Q = _)]
  have hn : T-13/1000*P < Real.sqrt a+Q := by
    by_contra! hn
    have ht' : min (Real.sqrt a + Q) T - (T-13/1000*P) ≤ 0 :=
      sub_nonpos.mpr ((min_le_left ..).trans hn)
    unfold premium at hw
    rw [max_eq_right ht',mul_zero] at hw
    exact hw (mul_nonneg (by positivity) (le_max_right ..))
  have hma : max (min (Real.sqrt a+Q) T-(T-13/1000*P)) 0 ≤
      Real.sqrt a + max (min Q T-(T-13/1000*P)) 0 := by
    have ha' := Real.sqrt_nonneg a
    refine max_le ?_ (add_nonneg ha' (le_max_right ..))
    refine le_trans ?_ (add_le_add le_rfl (le_max_left ..))
    rcases le_total Q T with h|h
    · rw [min_eq_left h]
      linarith only [min_le_left (Real.sqrt a+Q) T]
    rw [min_eq_right h]
    linarith only [min_le_right (Real.sqrt a+Q) T,ha']
  let r : ℝ := 49/50
  have hs' := slice (show 0 ≤ L/r by unfold r; positivity) ha hq (rfl : Real.sqrt a+Q = _)
  unfold r at hs'
  have hx := mul_le_mul_of_nonneg_right hslope (Real.sqrt_nonneg a)
  rw [mul_assoc,Real.mul_self_sqrt ha] at hx
  unfold premium
  have hy : 2*T - 410/10000*P ≤ Real.sqrt a + 2*Q := by linarith only [hs,hn]
  have hz := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg a)
  have hm := mul_le_mul_of_nonneg_left hma (show 0 ≤ 27/16*(280/100000)*P by positivity)
  have hu := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg a)
  linarith only [hx,hs',hz,hm,hu,mul_nonneg hp.le (Real.sqrt_nonneg a)]

end CondensedDeep
