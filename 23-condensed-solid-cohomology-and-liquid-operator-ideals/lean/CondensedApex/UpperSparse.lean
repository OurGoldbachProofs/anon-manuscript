import CondensedApex.UpperWidth
import CondensedApex.UpperGain

noncomputable section

namespace CondensedApex.Roll
open CondensedDeep CondensedAnalytic.LiquidTheory.Price Finset
open CondensedAnalytic.OperatorIdeals.C1 hiding total
open CondensedFrontier.Price

def marginal (l c : ℝ) := (l-c)*(1-594/1000000)/(3*(35/64)*(3/4)^4)
def fixed (l c H : ℝ) := l*(1-H)-marginal l c*(1-35/64)-
    (l-c)*(1-2/3*(3/4)^2+4*(95/100000)/(3/4)^2)

open CondensedApex.Scale (SlopeOK)

structure Terms (m R l c H t : ℝ) : Prop where
  mpos : 0 < m
  bound : m ≤ 18/10
  Rpos : 0 < R
  Rle : R ≤ 1
  scale : 0 < t
  small : t ≤ 1/2
  low : SlopeOK (5/16) l R
  high : SlopeOK (15/64) c R
  slope : c < l
  leverage : l*R ≤ 1/10
  discount : 0 < fixed l c H
  split : 4 ≤ 27*(fixed l c H)^2*marginal l c*(1-297/1000000)^2*(27/16)*(7*m^2)^2
  saving : (1313/1000000)^5 < (12*(l*R)*(2/3*H-2/7*t^2))^5*t^6

def Menu (w : ℝ) : Prop :=
  ∃ m R l c H t, R ≤ w*m^2 ∧ Terms m R l c H t ∧
    ∀ x : ℝ, 8/10 ≤ x → x ≤ 9795/10000 → m*w+4411/1000000 ≤ shape w x

lemma segment {a b w m H t l c x y : ℝ} (hw : a ≤ w) (hw' : w ≤ b)
    (h₀ : 0 ≤ a) (hB : Terms m (a*m^2) l c H t) (ha : contact a x (m*a+4411/1000000))
    (hb : contact b y (m*b+4411/1000000)) : Menu w := by
  exact ⟨m,a*m^2,l,c,H,t,mul_le_mul_of_nonneg_right hw (sq_nonneg _),hB,
    fun _ hz hz' => chord_test h₀ hw hw' ha hb hz hz'⟩

theorem supply {w : ℝ} (h : 64/1000 ≤ w) (h' : w ≤ 129/1000) : Menu w := by
  rcases le_total w (800/10000) with hr|h0
  · apply segment (m := 179054/100000) (H := 74306/1000000) (t := 256/1000)
      (l := 1064759/10000000) (c := 794119/10000000)
      (x := 95736053/100000000) (y := 94672042/100000000) h hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [contact,shape,CondensedFrontier.Price.slope]
  rcases le_total w (1000/10000) with hr|h1
  · apply segment (m := 176477/100000) (H := 61984/1000000) (t := 234/1000)
      (l := 1069935/10000000) (c := 796970/10000000)
      (x := 94672042/100000000) (y := 93343989/100000000) h0 hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [contact,shape,CondensedFrontier.Price.slope]
  rcases le_total w (1150/10000) with hr|h2
  · apply segment (m := 174338/100000) (H := 53004/1000000) (t := 216/1000)
      (l := 1076504/10000000) (c := 800571/10000000)
      (x := 93343989/100000000) (y := 92349718/100000000) h1 hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [contact,shape,CondensedFrontier.Price.slope]
  rcases le_total w (1220/10000) with hr|h3
  · apply segment (m := 173305/100000) (H := 49898/1000000) (t := 210/1000)
      (l := 1081567/10000000) (c := 803333/10000000)
      (x := 92349718/100000000) (y := 91886329/100000000) h2 hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [contact,shape,CondensedFrontier.Price.slope]
  rcases le_total w (1260/10000) with hr|h4
  · apply segment (m := 172708/100000) (H := 47621/1000000) (t := 205/1000)
      (l := 1083853/10000000) (c := 804577/10000000)
      (x := 91886329/100000000) (y := 91621723/100000000) h3 hr (by norm_num)
    · constructor <;> norm_num [SlopeOK,fixed,marginal]
    all_goals norm_num [contact,shape,CondensedFrontier.Price.slope]
  apply segment (m := 172257/100000) (H := 45539/1000000) (t := 200/1000)
    (l := 1085092/10000000) (c := 805249/10000000)
    (x := 91621723/100000000) (y := 91423362/100000000) h4 h' (by norm_num)
  · constructor <;> norm_num [SlopeOK,fixed,marginal]
  all_goals norm_num [contact,shape,CondensedFrontier.Price.slope]

variable {I : Type} [DecidableEq I] {u : I → ℝ} {s : Finset I} {L : ℝ}

lemma choose_size {U : ℝ} (hu : 0 < U) (hb : 7*U ≤ 129/1000) :
    ∃ k : ℕ, 0 < k ∧ 64/1000 ≤ (↑(7*k):ℝ)*U ∧ (↑(7*k):ℝ)*U ≤ 129/1000 := by
  let k := ⌈64/(7000*U)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  refine ⟨k,hk,?_,?_⟩
  · have he := (div_le_iff₀ (show 0 < 7000*U by positivity)).mp (Nat.le_ceil (64/(7000*U)))
    push_cast
    change 64 ≤ (k:ℝ)*(7000*U) at he
    linarith only [he]
  by_cases he : k = 1
  · simpa [he] using hb
  have hn : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hlt : (k:ℝ) < 64/(7000*U)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at hlt
  push_cast
  linarith only [hlt,mul_le_mul_of_nonneg_right hn hu.le]

lemma purchase (h : Axis u s L) (hd : 1-load u s L s ≤ 594/1000000)
    (hb : 7*density u s ≤ 129/1000) :
    ∃ (k : ℕ) (p : Finset I) (m R l c H t : ℝ), p ⊆ s ∧ p.card = 7*k ∧
      Terms m R l c H t ∧ R ≤ mass u p / mass u s ∧
      7*k*m^2*(mass u s)^2 ≤ (total u s)^2*mass u p := by
  obtain ⟨k,hk,hl,hr⟩ := choose_size (den_pos h.nn h.pos) hb
  obtain ⟨m,R,l,c,H,t,hR,B,hf⟩ := supply hl hr
  have hp := h.pos
  have hs := h.length
  have hn : 7*k ≤ s.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ hp
    unfold density at hr
    field_simp at hr
    linarith only [CondensedDeepExt.Price.width_mass h.nn s,hr,sq_nonneg (total u s)]
  have hq := h.reserve_nn (show (0:ℝ) ≤ 3/4 by norm_num)
  have hh' := B.mpos
  obtain ⟨p,hh,hc,hm⟩ := broad h hd (show 0 < 7*k by omega) hn rfl hr
    (mul_le_mul_of_nonneg_right (show m ≤ 1879/1000 by linarith only [B.bound])
      (show 0 ≤ (↑(7*k):ℝ)*density u s by linarith only [hl]))
    (fun r hr hr' => (weighted_arc h hr hr').trans (show tax _ ≤ 4411/1000000 by
      unfold tax; linarith only [hd,hq])) hf
  have hm' := hh'
  have hq := CondensedDeepExt.Price.width_mass h.nn p
  rw [hc] at hq
  have hn' : (0:ℝ) < ↑(7*k) := by positivity
  have hm₀ := pow_le_pow_left₀ (mul_nonneg hm'.le (by linarith only [hl])) hm 2
  unfold density height at hm₀
  field_simp at hm₀
  have hw : (↑(7*k):ℝ)*m^2*mass u s^2 ≤ (total u s)^2*mass u p := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hm₀,mul_le_mul_of_nonneg_right hq (sq_nonneg (total u s))]
  refine ⟨k,p,m,R,l,c,H,t,hh,hc,B,hR.trans ?_,by push_cast at hw; exact hw⟩
  unfold density
  field_simp
  linarith only [hw]

end CondensedApex.Roll
