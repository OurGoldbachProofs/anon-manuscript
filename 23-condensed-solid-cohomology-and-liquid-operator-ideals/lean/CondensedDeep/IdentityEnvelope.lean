import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Optimization of the rank layers, including the integer rounding error
and the cubic restriction on a possible finite identity exponent. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

noncomputable section
namespace CondensedDeep.Envelope

def denom (a : ℝ) := 4*a^2 - 10*a + 5
def numer (a : ℝ) := 2*(a-2)*(3*a-2)
def peak (a : ℝ) := numer a / denom a
def budget (a x w y : ℝ) := 4*x-5*x^2/2-w^2/2+w*y-a*y*(y+2-2*x)
def threshold (a x : ℝ) := min x (2*a*(1-x)/(1-2*a))
def update (a : ℝ) := 1 + peak a / (1 + peak a)
def cubic (x : ℝ) := 10*x^3-30*x^2+23*x-1

variable {a x y w : ℝ}

lemma denom_pos (hh : a ≤ 2/5) : 0 < denom a := by
  unfold denom
  linarith only [hh,sq_nonneg a]

lemma peak_bounds (hl : 7/18 ≤ a) (hh : a ≤ 2/5) :
    20/13 ≤ peak a ∧ peak a < 2 := by
  have hd := denom_pos hh
  unfold peak
  rw [le_div_iff₀ hd,div_lt_iff₀ hd]
  unfold denom numer
  constructor
  · nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2/5+a by linarith)]
  nlinarith only [sq_nonneg a,hh]

lemma left_region (hl : 7/18 ≤ a) (hh : a ≤ 2/5)
    (hx : x ≤ 2*a) (hy : 0 ≤ y) : budget a x x y ≤ peak a := by
  refine le_trans ?_ (peak_bounds hl hh).1
  unfold budget
  have ha : 0 ≤ a := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hy,
    mul_nonneg ha (sq_nonneg (x-y)),mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg x),
    sq_nonneg (13*x-10)]

lemma square_identity (hw : (1-2*a)*w = 2*a*(1-x)) :
    2*(1-2*a)*(numer a - budget a x w y * denom a) =
      (denom a*x - 4*(1-a)^2)^2 + 2*(1-2*a)*denom a*a*(y-w)^2 := by
  unfold numer denom budget
  linear_combination - (4*a^2-10*a+5)*(2*a*w+2*a*x-4*a*y-2*a-w+2*y)*hw

theorem bound (hl : 7/18 ≤ a) (hh : a ≤ 2/5) (x : ℝ) (hy : 0 ≤ y) :
    budget a x (threshold a x) y ≤ peak a := by
  have hp : 0 < 1-2*a := by linarith
  have ha : 0 ≤ a := by linarith
  have hd := denom_pos hh
  by_cases hx : x ≤ 2*a*(1-x)/(1-2*a)
  · rw [threshold,min_eq_left hx]
    apply left_region hl hh _ hy
    rw [le_div_iff₀ hp] at hx
    linarith
  rw [threshold,min_eq_right (le_of_not_ge hx),peak,le_div_iff₀ hd,← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(1-2*a) by positivity)
  rw [square_identity (by field_simp)]
  positivity

lemma threshold_mem (hl : 7/18 ≤ a) (hh : a ≤ 2/5) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ threshold a x ∧ threshold a x ≤ 1 := by
  have hp : 0 < 1-2*a := by linarith
  have ha : 0 ≤ a := by linarith
  exact ⟨le_min hx (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx')) hp.le),
    (min_le_left _ _).trans hx'⟩

theorem rounded_bound (hl : 7/18 ≤ a) (hh : a ≤ 2/5) {r : ℝ} (hr : 0 < r)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (h₁ : w ≤ threshold a x) (h₂ : threshold a x ≤ w + 1/r) :
    budget a x w y + (x-w)/(2*r) ≤ peak a + 2/r := by
  have ht := (threshold_mem hl hh hx hx').2
  have h₃ : threshold a x ^ 2 - w^2 ≤ 2/r := by
    have h := mul_le_mul_of_nonneg_right (show threshold a x-w ≤ 1/r by linarith)
      (show 0 ≤ threshold a x+w by linarith)
    have h' := mul_le_mul_of_nonneg_left (show threshold a x+w ≤ 2 by linarith)
      (show 0 ≤ 1/r by positivity)
    have he : 1/r*2 = 2/r := by ring
    linarith only [h,h',he]
  have h₄ : (x-w)/(2*r) ≤ 1/r := by field_simp; linarith
  have h₅ := bound hl hh x hy
  have h₆ : 2/r = 2*(1/r) := by ring
  unfold budget at *
  linarith only [h₃,h₄,h₅,h₆,mul_le_mul_of_nonneg_right h₁ hy]

theorem exact_peak :
    peak (7/18) = 435/278 ∧ update (7/18) = 1148/713 ∧
    update (7/18) < 29/18 ∧
    budget (7/18) (121/139) (threshold (7/18) (121/139)) (63/139) = peak (7/18) := by
  norm_num [peak,update,numer,denom,budget,threshold,min_def]

lemma update_eq (hl : 7/18 ≤ a) (hh : a ≤ 2/5) :
    update a = 2 - denom a / (denom a + numer a) := by
  have hd := denom_pos hh
  have hn : 0 < numer a := by
    have h := (peak_bounds hl hh).1
    rw [peak,le_div_iff₀ hd] at h
    exact lt_of_lt_of_le (by positivity) h
  unfold update peak
  field_simp
  ring

theorem update_cubic {b : ℝ} (hl : 8/5 ≤ b) (hh : b ≤ 29/18)
    (h : b ≤ update (2-b)) : cubic b ≤ 0 := by
  have ha : 7/18 ≤ 2-b := by linarith
  have ha' : 2-b ≤ 2/5 := by linarith
  rw [update_eq ha ha'] at h
  have hd := denom_pos ha'
  have hn := (peak_bounds ha ha').1
  rw [peak,le_div_iff₀ hd] at hn
  have h' := (div_le_iff₀ (show 0 < denom (2-b) + numer (2-b) by linarith)).mp
    (show denom (2-b)/(denom (2-b)+numer (2-b)) ≤ 2-b by linarith)
  unfold denom numer at h'
  unfold cubic
  linarith only [h']

theorem cubic_increasing {b c : ℝ} (hb : 8/5 ≤ b) (h : b < c) : cubic b < cubic c := by
  have h' : 0 < 10*(c^2+c*b+b^2)-30*(b+c)+23 := by
    nlinarith only [h,hb,sq_nonneg (c-8/5),sq_nonneg (b-8/5),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hb.trans h.le))]
  unfold cubic
  linarith only [mul_pos (sub_pos.mpr h) h']

theorem unique_root :
    ∃! x : ℝ, 8/5 ≤ x ∧ x ≤ 29/18 ∧ cubic x = 0 := by
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (by norm_num : (8:ℝ)/5 ≤ 29/18)
    (show ContinuousOn cubic _ by unfold cubic; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (cubic (8/5)) (cubic (29/18)) by norm_num [cubic])
  refine ⟨x,⟨hx.1,hx.2,hz⟩,?_⟩
  rintro y ⟨hy,_,he⟩
  exact (lt_trichotomy y x).elim (fun h => by linarith only [cubic_increasing hy h,hz,he])
    (fun h => h.elim id (fun h' => by linarith only [cubic_increasing hx.1 h',hz,he]))

theorem decimal_cut {b : ℝ} (hh : b ≤ 29/18)
    (h : 8/5 ≤ b → b ≤ update (2-b)) :
    b < 1610045631011/1000000000000 := by
  by_contra! he
  have hl : 8/5 ≤ b := by linarith
  have h₁ := update_cubic hl hh (h hl)
  have h₂ : 0 < cubic (1610045631011/1000000000000) := by norm_num [cubic]
  rcases he.eq_or_lt with h'|h'
  · rw [h'] at h₂
    exact (not_lt.mpr h₁) h₂
  exact (not_lt.mpr h₁) (h₂.trans (cubic_increasing (by norm_num) h'))

end CondensedDeep.Envelope
