module
public import DualSmaleMeanValue.DsmVariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

variable {ι : Type} [DecidableEq ι] (s : Finset ι) (w : ι → ℂ)

lemma weighted_bound {B : ℝ} (hb : 0 ≤ B) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1)
    (h : (pack s w).eval 1 = 0)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ‖area (X * pack ((s.erase i).erase j) w)‖ ≤ B) :
    ‖(s.card:ℂ) - (∑ i ∈ s, w i) * (((s.card:ℂ)+1) * area (pack s w))‖ ≤
      ((s.card:ℝ)^2 - ‖∑ i ∈ s, w i‖^2)*B := by
  have e := congrArg norm (variance_identity s w h)
  rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at e
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← e,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (variance s w hw) hb)
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  by_cases hij : i = j
  · simp [hij]
  rw [cuts_diff s w hi hj, ← mul_assoc, norm_mul,norm_mul,←sq]
  exact mul_le_mul_of_nonneg_left (hB i hi j hj hij) (sq_nonneg _)

lemma scalar_gap {N u B : ℝ} (hb : 0 ≤ B) (hs : B * (2*N) < 1)
    (hu : u ≤ N) (hle : N-u ≤ (N^2-u^2)*B) : u = N := by
  by_contra h
  have hp := sub_pos.mpr (hu.lt_of_ne h)
  have he : (N+u)*B < 1 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left he hp]

theorem small_error {B : ℝ} (hb : 0 ≤ B) (hs : B * (2*s.card) < 1)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) (h : (pack s w).eval 1 = 0)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ‖area (X * pack ((s.erase i).erase j) w)‖ ≤ B)
    (hsmall : ‖((s.card:ℂ)+1) * area (pack s w)‖ ≤ 1) :
    ∀ i ∈ s, ∀ j ∈ s, w i = w j := by
  have hsum : ‖∑ i ∈ s, w i‖ ≤ s.card := (norm_sum_le _ _).trans (by
    simpa using Finset.sum_le_sum hw)
  have H := weighted_bound s w hb hw h hB
  have e := (norm_sub_norm_le _ _).trans H
  rw [Complex.norm_natCast,norm_mul] at e
  have he := scalar_gap hb hs hsum (le_trans
    (sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg _) hsmall) _) e)
  have hv := variance s w hw
  rw [he,sub_self,mul_zero] at hv
  have eq := le_antisymm hv (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro i hi j hj
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp eq i hi
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 j hj
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))

theorem concentration {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hn : 3 ≤ s.card) (hg : 2 < ((s.card:ℝ)-1)*b^2)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) (h : (pack s w).eval 1 = 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ∑ k ∈ (s.erase i).erase j, ‖1-w k‖ ≤ ((s.card:ℝ)-2)*(1-b))
    (hsmall : ‖((s.card:ℂ)+1) * area (pack s w)‖ ≤ 1) :
    ∀ i ∈ s, ∀ j ∈ s, w i = w j := by
  have hp : (3:ℝ) ≤ s.card := by exact_mod_cast hn
  have ht : 0 < (s.card:ℝ)-1 := by linarith
  apply small_error s w (B:=1/(((s.card:ℝ)-1)*s.card*b^2))
    (by positivity) _ hw h _ hsmall
  · rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_left hg (show 0 < (s.card:ℝ) by linarith)]
  intro i hi j hj hne
  have hc : (((s.erase i).erase j).card : ℝ) = (s.card:ℝ)-2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩),
      Finset.card_erase_of_mem hi, Nat.cast_sub (by omega),Nat.cast_sub (by omega),
      Nat.cast_one]
    ring
  have bnd := area_pair_bound ((s.erase i).erase j) (w:=w) hb hb1
    (by rw [hc]; exact hd i hi j hj hne)
  rw [hc, show (s.card:ℝ)-2+1 = (s.card:ℝ)-1 by ring,sub_add_cancel] at bnd
  exact bnd

#print axioms weighted_bound
#print axioms scalar_gap
#print axioms small_error
#print axioms concentration

end DualSmaleMeanValue
