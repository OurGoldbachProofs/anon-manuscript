import Mathlib
import EffectiveDiscriminantsAndMalle.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.KummerCount

variable {A B : Type} (w : Interfaces.KummerBoxes A B)

def volume (m : ℕ) : ℕ := w.base ^ 4 * 4 ^ m

theorem sieve (m i : ℕ) (hi : i ≤ m) :
    volume w m ≤ 64 * (w.good m i).card := by
  unfold volume
  have h := w.crt m i hi
  have g := w.largePrimes m i hi
  omega

theorem injectiveMarked {m i j : ℕ} {a b : A}
    (ha : a ∈ w.good m i) (hb : b ∈ w.good m j) (h : w.fieldOf a = w.fieldOf b) :
    a = b := by
  have hh := w.kummer m i j a b ha hb h
  simpa only [w.marked m i a ha, w.marked m j b hb,
    show (2 * 1 : ℕ) % 3 = 2 by decide, show (2 * 0 : ℕ) % 3 = 0 by decide,
    show ((1 : ℕ) = 2) = False by decide, show ((1 : ℕ) = 0) = False by decide,
    or_false] using hh

theorem discriminant (m i : ℕ) {a : A} (ha : a ∈ w.good m i) :
    w.disc (w.fieldOf a) ≤ (16000 * volume w m) ^ 2 := by
  rw [w.tower m i a ha]
  have hn : w.normProduct a ≤ 16 * volume w m := w.boxNorm m i a ha
  calc
    _ ≤ 27 * (27 ^ 2 * (7 * w.normProduct a) ^ 2) :=
      Nat.mul_le_mul_left _ (w.orderDisc m i a ha)
    _ ≤ 27 * (27 ^ 2 * (7 * (16 * volume w m)) ^ 2) := by gcongr
    _ = 246903552 * volume w m ^ 2 := by ring
    _ ≤ 256000000 * volume w m ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem sumBoxes (m : ℕ) {x : ℝ} (hx : ((16000 : ℝ) * volume w m) ^ 2 ≤ x) :
    (m + 1) * volume w m ≤ 64 * (w.bounded x).card := by
  classical
  let s := Finset.range (m + 1)
  have h : (↑s : Set ℕ).PairwiseDisjoint (w.good m) :=
    fun i _ j _ hij => w.separated m i j hij
  have hcard : (s.biUnion (w.good m)).card ≤ (w.bounded x).card := by
    apply Finset.card_le_card_of_injOn w.fieldOf
    · intro a ha
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
      apply (w.membership _ _).mpr
      exact le_trans (by exact_mod_cast discriminant w m i hi) hx
    · intro a ha b hb hab
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
      exact injectiveMarked w hi hj hab
  rw [Finset.card_biUnion h] at hcard
  calc
    _ = ∑ _i ∈ s, volume w m := by simp [s]
    _ ≤ ∑ i ∈ s, 64 * (w.good m i).card := by
      apply Finset.sum_le_sum
      exact fun i hi => sieve w m i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hcard

theorem geometricStep {x d : ℝ} (hd : 1 ≤ d) (hx : d ^ 2 ≤ x) :
    ∃ m : ℕ, d * 16 ^ m ≤ x ∧ x < d * 16 ^ (m + 1) ∧
      Real.log x ≤ 6 * ((m : ℝ) + 1) := by
  have hpos : 0 < d := by linarith
  have hd' : d ≤ x := le_trans (by nlinarith only [hd]) hx
  have hx' : 0 < x := hpos.trans_le hd'
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near ((one_le_div hpos).mpr hd') (by norm_num : (1 : ℝ) < 16)
  rw [le_div_iff₀ hpos, mul_comm] at lo
  rw [div_lt_iff₀ hpos, mul_comm] at hi
  refine ⟨m, lo, hi, ?_⟩
  have hlog := Real.log_le_log (by positivity) hx
  have hu := Real.log_lt_log hx' hi
  rw [Real.log_pow] at hlog
  rw [Real.log_mul hpos.ne' (by positivity), Real.log_pow] at hu
  have hsmall : Real.log 16 < 3 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  push_cast at hlog hu
  linarith only [hlog, hu, mul_lt_mul_of_pos_left hsmall
    (show 0 < (m : ℝ) + 1 by positivity)]

theorem effectiveLower {x : ℝ} (hx : ((16000 * (w.base : ℝ) ^ 4) ^ 2) ^ 2 ≤ x) :
    Real.sqrt x * Real.log x ≤ 24576000 * (w.bounded x).card := by
  have hb : 1 ≤ (w.base : ℝ) := by exact_mod_cast w.positive
  have hd : 1 ≤ (16000 * (w.base : ℝ) ^ 4) ^ 2 := by
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb))
  obtain ⟨m, lo, hi, hl⟩ := geometricStep hd hx
  have hdv : (16000 * (w.base : ℝ) ^ 4) ^ 2 * 16 ^ m =
      (16000 * (volume w m : ℝ)) ^ 2 := by
    unfold volume
    push_cast
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
    ring
  rw [hdv] at lo
  rw [pow_succ (16 : ℝ) m, ← mul_assoc, hdv] at hi
  have hs : Real.sqrt x ≤ 64000 * volume w m := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, hi.le.trans (by ring_nf; exact le_rfl)⟩
  have hc : ((m : ℝ) + 1) * volume w m ≤ 64 * (w.bounded x).card := by
    exact_mod_cast sumBoxes w m lo
  calc
    _ ≤ Real.sqrt x * (6 * ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg x)
    _ ≤ 64000 * volume w m * (6 * ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by linarith only [hc]

theorem noOriginalEstimate (c x₀ : ℝ) :
    ∃ x : ℝ, x₀ ≤ x ∧ c * Real.sqrt x < (w.bounded x).card := by
  let a := ((16000 * (w.base : ℝ) ^ 4) ^ 2) ^ 2
  let x := max (max x₀ a) (Real.exp (24576000 * c + 1))
  have he : Real.exp (24576000 * c + 1) ≤ x := le_max_right _ _
  have hx : 0 < x := (Real.exp_pos _).trans_le he
  have hlog := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hlog
  have hg := mul_lt_mul_of_pos_left (show 24576000 * c < Real.log x by linarith)
    (Real.sqrt_pos_of_pos hx)
  have h := effectiveLower w (x := x) ((le_max_right x₀ a).trans (le_max_left _ _))
  exact ⟨x, (le_max_left x₀ a).trans (le_max_left _ _), by linarith only [h, hg]⟩

end EffectiveDiscriminantsAndMalle.KummerCount

#print axioms EffectiveDiscriminantsAndMalle.KummerCount.sieve
#print axioms EffectiveDiscriminantsAndMalle.KummerCount.injectiveMarked
#print axioms EffectiveDiscriminantsAndMalle.KummerCount.discriminant
#print axioms EffectiveDiscriminantsAndMalle.KummerCount.sumBoxes
#print axioms EffectiveDiscriminantsAndMalle.KummerCount.geometricStep
#print axioms EffectiveDiscriminantsAndMalle.KummerCount.effectiveLower
#print axioms EffectiveDiscriminantsAndMalle.KummerCount.noOriginalEstimate
#print axioms EffectiveDiscriminantsAndMalle.KummerCount.volume
