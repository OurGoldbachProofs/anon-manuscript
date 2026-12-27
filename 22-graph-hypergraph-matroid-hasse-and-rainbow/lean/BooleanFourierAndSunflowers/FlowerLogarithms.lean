module
public import BooleanFourierAndSunflowers.FlowerMatching
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Flower

open Finset
variable {α : Type*} [DecidableEq α]


open scoped Classical
variable {F : Finset (Finset α)} {κ : ℝ} {w t c r m : ℕ}

def SpreadAt (F : Finset (Finset α)) (κ : ℝ) : Prop :=
  ∀ T, (#(star F T) : ℝ) ≤ (#F : ℝ) / κ^(#T)

theorem SpreadAt.to_nat (h : SpreadAt F κ) (hm : (m : ℝ) ≤ κ) (hκ : 0 < κ) :
    Spread F m := by
  intro T
  have he : (m : ℝ)^#T * (#(star F T) : ℝ) ≤ (#F : ℝ) := by
    apply le_trans _ ((le_div_iff₀' (pow_pos hκ _)).mp (h T))
    gcongr
  exact_mod_cast he

theorem threshold_le_log (hw : 1 ≤ w) (r : ℕ) :
    (threshold w r : ℝ) ≤ 512*r*Real.log (w+1) := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := lt_of_lt_of_le zero_lt_one hw'
  have ht : (2 : ℝ)^Nat.log 2 w ≤ w := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hw)
  have hlog := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at hlog
  have h2 : 1/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num) using 1
    norm_num
  have hm := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 w))
  have hsq : 2^2 * (w : ℝ) ≤ (w+1 : ℝ)^2 := by nlinarith [sq_nonneg ((w : ℝ)-1)]
  have hplus := Real.log_le_log (by positivity) hsq
  rw [Real.log_mul (by norm_num) hw0.ne', Real.log_pow, Real.log_pow] at hplus
  norm_num at hplus
  have hk : (Nat.log 2 w : ℝ) + 2 ≤ 4 * Real.log (w+1) := by linarith
  unfold threshold
  push_cast
  calc
    _ ≤ 128 * (r : ℝ) * (4 * Real.log (w+1)) := by gcongr
    _ = _ := by ring

variable [Fintype α]

theorem logarithmic_matching (hu : Uniform F w) (hn : F.Nonempty) (h : SpreadAt F κ)
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hk : 512*r*Real.log (w+1) ≤ κ) :
    ∃ G ⊆ F, Matching G ∧ #G = r := by
  have hp : 0 < threshold w r := Nat.mul_pos (Nat.mul_pos (by decide) hr) (by omega)
  have hκ : (threshold w r : ℝ) ≤ κ := (threshold_le_log hw r).trans hk
  exact spread_matching hu hn (h.to_nat hκ (lt_of_lt_of_le (by exact_mod_cast hp) hκ))
    hw hr le_rfl

theorem logarithmic_sunflower (hu : Uniform F w) (hw : 1 ≤ w) (hr : 1 ≤ r)
    (hn : (512*r*Real.log (w+1))^w < (#F : ℝ)) : Sunflower F r := by
  have hh := lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (threshold_le_log hw r) w) hn
  exact sunflower_of_threshold hu hr le_rfl (by exact_mod_cast hh)


/-- Probability of containing an edge under independent sampling. -/
def hitProbability (F : Finset (Finset α)) (p : ℝ) : ℝ :=
  ∑ X ∈ univ.filter (fun X => ¬ Miss F X), p^#X * (1-p)^(Fintype.card α - #X)

theorem total_weight (α : Type*) [DecidableEq α] [Fintype α] (hc : 1 ≤ c) :
    ∑ X : Finset α, (c-1)^(Fintype.card α - #X) = c^Fintype.card α := by
  let i : Fin c := ⟨0,hc⟩
  let S : Finset (Fin c) := {i}
  have hr : #(S) = 1 := card_singleton _
  calc
    _ = ∑ X : Finset α, #{χ : α → Fin c | draw S χ = X} := by
      apply sum_congr rfl
      intro X _
      rw [draw_fiber,hr,one_pow,one_mul,Fintype.card_fin]
    _ = _ := by rw [sum_card_fiberwise_eq_card_filter]; simp

theorem probability_identity (F : Finset (Finset α)) (hc : 1 ≤ c) :
    hitProbability F (1/c) = 1 - (missWeight F c : ℝ) / (c:ℝ)^(Fintype.card α) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hn : (0 : ℝ) < (c:ℝ)^(Fintype.card α) := by positivity
  let wgt := fun X : Finset α => (c-1)^(Fintype.card α - #X)
  have hsum : missWeight F c + (∑ X ∈ univ.filter (fun X => ¬ Miss F X), wgt X) =
      c^Fintype.card α := by
    unfold missWeight
    rw [sum_filter_add_sum_filter_not]
    exact total_weight α hc
  have he : (missWeight F c : ℝ) + (∑ X ∈ univ.filter (fun X => ¬ Miss F X), (wgt X : ℝ)) =
      (c:ℝ)^Fintype.card α := by exact_mod_cast hsum
  apply (mul_right_cancel₀ hn.ne')
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne',← he,add_sub_cancel_left]
  rw [he,hitProbability,sum_mul]
  apply sum_congr rfl
  intro X _
  rw [show 1 - 1/(c:ℝ) = ((c:ℝ)-1)/c by field_simp,div_pow,div_pow,one_pow,
      div_mul_div_comm,one_mul,← pow_add, Nat.add_sub_of_le (card_le_univ X),
      div_mul_cancel₀ _ hn.ne']
  unfold wgt
  rw [Nat.cast_pow,Nat.cast_sub hc,Nat.cast_one]

theorem rao_hitting (hu : Uniform F w) (hn : F.Nonempty) (h : SpreadAt F κ)
    (hc : 1 ≤ c) (ht : 1 ≤ t) (hk : 64 * ((c:ℝ)*t) ≤ κ)
    {ε : ℝ} (he : (w:ℝ) ≤ ε*2^t) :
    1 - ε ≤ hitProbability F (1/c) := by
  have hm : ((64*(c*t) : ℕ) : ℝ) ≤ κ := by exact_mod_cast hk
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) hm
  have hb := bernoulli_hitting hu hn (h.to_nat hm hκ) hc ht le_rfl
  have hb' : (2:ℝ)^t * missWeight F c ≤ w * (c:ℝ)^Fintype.card α := by exact_mod_cast hb
  rw [probability_identity F hc]
  refine sub_le_sub_left ?_ _
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2^t by positivity)
  exact hb'.trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans (le_of_eq (by ring)))

end BooleanFourierAndSunflowers.Flower
