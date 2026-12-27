import EffectiveZeroSpacingAndShortPrimes.AlternativeHypothesis
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveZeroSpacingAndShortPrimes

attribute [local instance] period_pos

noncomputable def bond (k : ℤ) : ℝ := 2 * deduction k - if k = 0 then 1 else 0

theorem bond_probability : HasSum bond 1 := by
  have h := Complex.reCLM.hasSum (periodic_series 0 (by norm_num))
  have h' : HasSum deduction 1 := by
    simpa [Complex.reCLM_apply, QuotientAddGroup.mk_zero] using h
  have t := (h'.mul_left 2).sub (hasSum_ite_eq (0 : ℤ) (1 : ℝ))
  norm_num at t
  exact t

theorem bond_odd (k : ℤ) (h : Odd k) : bond k = 4 / (Real.pi^2 * (k : ℝ)^2) := by
  have hk : k ≠ 0 := by obtain ⟨z,hz⟩ := h; omega
  have he := comb_odd k h
  unfold combMass at he
  rw [bond, ite_eq_right hk]
  rw [show deduction k = 2 / (Real.pi^2 * (k : ℝ)^2) by linarith]
  ring

theorem bond_positive (k : ℤ) : 0 ≤ bond k := by
  by_cases e : k = 0
  · norm_num [e, bond, deduction, tentValue]
  rcases Int.even_or_odd k with h | h
  · have a := comb_even k e h
    unfold combMass at a
    rw [bond, ite_eq_right e]
    linarith
  rw [bond_odd k h]
  positivity

theorem matching_pair_law (k : ℤ) (h : k ≠ 0) :
    (1 - bond k) / 2 = combMass k := by
  rw [bond, ite_eq_right h, combMass]
  ring

noncomputable def feeLimit (k : ℤ) : ℝ :=
  7 * bond k - (if k = 1 then 7 * bond 1 else 0) -
    (if k = -1 then 7 * bond (-1) else 0) - (if k = 3 then 4 * bond 3 else 0) -
    (if k = -3 then 4 * bond (-3) else 0)

theorem fee_total :
    HasSum feeLimit (7 - 536 / (9 * Real.pi^2)) ∧ 7 - 536 / (9 * Real.pi^2) < 1 := by
  have h : HasSum feeLimit (7 * 1 - 7 * bond 1 - 7 * bond (-1) - 4 * bond 3 -
      4 * bond (-3)) :=
    ((((bond_probability.mul_left 7).sub (hasSum_ite_eq 1 (7 * bond 1))).sub
      (hasSum_ite_eq (-1) (7 * bond (-1)))).sub (hasSum_ite_eq 3 (4 * bond 3))).sub
        (hasSum_ite_eq (-3) (4 * bond (-3)))
  rw [bond_odd 1 (by decide), bond_odd (-1) (by decide), bond_odd 3 (by decide),
    bond_odd (-3) (by decide)] at h
  constructor
  · convert h using 1
    push_cast
    ring
  · rw [sub_lt_comm, lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, Real.pi_lt_d2]

theorem fee_cap (k : ℤ) :
    feeLimit k = (if |k| = 1 then 0 else if |k| = 3 then 3 else 7) * bond k := by
  by_cases h : k = 1 ∨ k = -1 ∨ k = 3 ∨ k = -3
  · rcases h with rfl | rfl | rfl | rfl <;> norm_num [feeLimit] <;> ring
  push Not at h
  have hn : |k| ≠ 1 ∧ |k| ≠ 3 := by
    rcases le_total k 0 with t | t
    · rw [abs_of_nonpos t]; omega
    · rw [abs_of_nonneg t]; omega
  rw [feeLimit, ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1,
    ite_eq_right h.2.2.2, ite_eq_right hn.1, ite_eq_right hn.2]
  ring

theorem mixture_fits (fee : ℤ → ℝ) (hn : ∀ k, 0 ≤ fee k)
    (hm : ∀ k, fee k ≤ (if |k| = 1 then 0 else if |k| = 3 then 3 else 7) * bond k) :
    Summable fee ∧ ∑' k, fee k < 1 := by
  have hu : ∀ k, fee k ≤ feeLimit k := fun k => by rw [fee_cap]; exact hm k
  have hs := Summable.of_nonneg_of_le hn hu fee_total.1.summable
  exact ⟨hs, lt_of_le_of_lt (hs.tsum_le_tsum hu fee_total.1.summable)
    (by rw [fee_total.1.tsum_eq]; exact fee_total.2)⟩

theorem motif_size (k : ℤ) (hk : 3 ≤ k) (ho : Odd k) :
    ∃ m : ℤ, 0 < m ∧ Odd m ∧ 3*m ≤ k ∧ k ≤ 3*m + 4 ∧ k ≤ 7*m := by
  obtain ⟨z,hz⟩ := ho
  refine ⟨2*((k-3)/6)+1, by omega, ⟨(k-3)/6,rfl⟩, ?_, ?_, ?_⟩ <;> omega

def hole (k m j : ℤ) : Prop := j % k < 3*m ∧ (j % k) % 3 = 0

def domino (k m j : ℤ) : Prop :=
  (j % k < 3*m ∧ (j % k) % 3 = 1) ∨ (3*m ≤ j % k ∧ (j % k - 3*m) % 2 = 0)

theorem motif_partition (k m j : ℤ) (hm : 0 < m) (hs : 3*m ≤ k)
    (he : (k-3*m)%2 = 0) :
    (hole k m j ∨ domino k m j ∨ domino k m (j-1)) ∧
    ¬ (hole k m j ∧ domino k m j) ∧ ¬ (hole k m j ∧ domino k m (j-1)) ∧
    ¬ (domino k m j ∧ domino k m (j-1)) ∧ ¬ (hole k m j ∧ hole k m (j-1)) := by
  have hp : 0 < k := by omega
  have h0 := Int.emod_nonneg j hp.ne'
  have h1 := Int.emod_lt_of_pos j hp
  have h : (j-1)%k = if j%k = 0 then k-1 else j%k-1 := by
    rw [sub_eq_add_neg, ← Int.emod_add_emod j k (-1)]
    split
    · rename_i e; rw [e, zero_add]
      calc
        _ = (-1 + k) % k := by simp
        _ = _ := by rw [show -1+k = k-1 by ring, Int.emod_eq_of_lt (by omega) (by omega)]
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold hole domino
  rw [h]
  split <;> omega

theorem four_sites (k m : ℤ) (hm : 0 < m) (hs : 3*m ≤ k)
    (he : (k-3*m)%2 = 0) (kept : ℤ → Prop)
    (hd : ∀ j, domino k m j → kept j ∨ kept (j+1)) (j : ℤ) :
    kept j ∨ kept (j+1) ∨ kept (j+2) ∨ kept (j+3) := by
  have h1 := (motif_partition k m (j+1) hm hs he).1
  have h2 := motif_partition k m (j+2) hm hs he
  rw [show j+1-1 = j by ring] at h1
  rw [show j+2-1 = j+1 by ring] at h2
  have e : domino k m j ∨ domino k m (j+1) ∨ domino k m (j+2) := by tauto
  rcases e with a | a | a
  · exact (hd _ a).imp_right Or.inl
  · have b := hd _ a
    rw [show j+1+1 = j+2 by ring] at b
    exact Or.inr (b.imp_right Or.inl)
  · have b := hd _ a
    rw [show j+2+1 = j+3 by ring] at b
    exact Or.inr (Or.inr b)

end EffectiveZeroSpacingAndShortPrimes
