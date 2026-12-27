import Mathlib
import OddCoveringSystemsDistortion.CoverColumns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

variable {s : Stage} {t : List Stage} {i j : ℕ}

def residueOf : List Class → ℕ → ℕ
  | [], _ => 0
  | c :: L, m => if c.2 = m then c.1 else residueOf L m

theorem residueOf_hit {L : List Class} (hd : Distinct L) {c : Class} (hc : c ∈ L) :
    residueOf L c.2 = c.1 := by
  induction L with
  | nil => simp at hc
  | cons b L ih =>
    rcases List.mem_cons.mp hc with he | he
    · simp [he, residueOf]
    · rw [residueOf]
      split
      · rename_i h
        exact congrArg Prod.fst (List.inj_on_of_nodup_map hd List.mem_cons_self hc h)
      · exact ih (List.nodup_cons.mp hd).2 he

theorem newBad_bound {L : List Class} (hd : Distinct L) (hv : Valid (s :: t)) (x : ℕ) :
    bitR (newBad L s t x) ≤ ∑ i ∈ Finset.range s.2.1,
      column s t (i + 1) (fun m => residueOf L (m * s.1 ^ (i + 1))) x := by
  by_cases h : newBad L s t x = true
  · rw [h, show bitR true = 1 by rfl]
    simp only [newBad, arrived, decide_eq_true_eq] at h
    obtain ⟨c,hc,hm,hnot,he⟩ := h
    obtain ⟨i,hi,k,hk,hki⟩ := split_divisor hv hm
    cases i with
    | zero =>
      simp only [pow_zero, mul_one] at hki
      exact (hnot (hki ▸ (Nat.mem_divisors.mp hk).1)).elim
    | succ i =>
      apply le_trans _ (Finset.single_le_sum (fun _ _ => column_nonneg _ _ _ _ _)
        (Finset.mem_range.mpr (show i < s.2.1 from hi)))
      unfold column
      apply le_trans _ (Finset.single_le_sum (fun _ _ => (mark_bounds _ _ _).1) hk)
      rw [hki, residueOf_hit hd hc, mark_eq_one (show Nat.ModEq c.2 x c.1 from he)]
  · rw [show bitR (newBad L s t x) = 0 by simp [bitR,h]]
    exact Finset.sum_nonneg fun _ _ => column_nonneg _ _ _ _ _

theorem mean_column (hv : Valid (s :: t)) (hi : i ≤ s.2.1) (a : ℕ → ℕ) (x : ℕ) :
    meanR (s.1 ^ s.2.1) (fun y => column s t i a (x + sizeQ t * y)) ≤
    1 / (s.1 : ℚ) ^ i * tally t a x := by
  simp only [column, mean_sum, tally, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  by_cases h : Nat.ModEq m x (a m)
  · rw [mark_eq_one h, mul_one]
    have h' := mean_mark (block_pos hv) (pow_dvd_pow _ hi) (divisor_coprime hv hi) (a m) x
    rw [Nat.cast_pow] at h'
    exact (mean_mono fun y _ => mark_down (Nat.dvd_mul_left _ _)).trans h'
  · rw [mark_eq_zero h, mul_zero]
    apply le_trans _ (mean_const (block_pos hv) 0).le
    apply mean_mono
    intro y _
    exact (mark_old_le (Nat.mem_divisors.mp hm).1 i (a m) x y).trans_eq (mark_eq_zero h)

def stripSum (s : Stage) : ℚ := ∑ i ∈ Finset.range s.2.1, 1 / (s.1 : ℚ) ^ (i + 1)

def envelope (L : List Class) (s : Stage) (t : List Stage) (x : ℕ) : ℚ :=
  ∑ i ∈ Finset.range s.2.1, 1 / (s.1 : ℚ) ^ (i + 1) *
    tally t (fun m => residueOf L (m * s.1 ^ (i+1))) x

theorem alpha_le {L : List Class} (hd : Distinct L) (hv : Valid (s :: t)) (x : ℕ) :
    alpha L s t x ≤ envelope L s t x := by
  apply (mean_mono fun y _ => newBad_bound hd hv (x + sizeQ t * y)).trans
  rw [mean_sum]
  exact Finset.sum_le_sum fun i hi => mean_column hv (Finset.mem_range.mp hi) _ x

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.residueOf_hit
#print axioms OddCoveringSystemsDistortion.newBad_bound
#print axioms OddCoveringSystemsDistortion.mean_column
#print axioms OddCoveringSystemsDistortion.alpha_le
