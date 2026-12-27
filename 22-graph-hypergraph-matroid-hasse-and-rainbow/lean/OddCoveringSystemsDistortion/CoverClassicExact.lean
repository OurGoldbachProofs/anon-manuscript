import Mathlib
import OddCoveringSystemsDistortion.CoverClassicBernoulli

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace OddCoveringSystemsDistortion

/-- Integer evaluation, carrying the common denominator of the remaining prime block. -/
def sqDen : List ℕ → ℕ
  | [] => 1000000000000
  | p :: ps => (p - sqThreshold p) * sqDen ps

def sqNum : List ℕ → ℕ → ℕ
  | [], k => 2018653656 * 4^k
  | p :: ps, k => (p - sqThreshold p - 1) * sqNum ps k + sqNum ps (k+1) +
      (2^k - sqThreshold p) * sqDen ps

theorem sqThreshold_lt {p : ℕ} (h : 3 ≤ p) : sqThreshold p < p := by
  have := sqThreshold_bounds h
  omega

theorem sqDen_pos (ps : List ℕ) (h : ∀ p ∈ ps, 3 ≤ p) : 0 < sqDen ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    exact Nat.mul_pos (Nat.sub_pos_of_lt (sqThreshold_lt (h p (by simp))))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem sqCast_sub (n d : ℕ) : ((n - d : ℕ) : ℚ) = max 0 ((n : ℚ) - d) := by
  rcases le_total d n with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]

theorem sqBill_small {p : ℕ} (h : 3 ≤ p) (hu : p ≤ 512) (k : ℕ) :
    sqBill p k = ((2^k - sqThreshold p : ℕ) : ℚ) / (p - (sqThreshold p : ℚ)) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq : (sqThreshold p : ℚ) < p := Nat.cast_lt.mpr (sqThreshold_lt h)
  rw [sqBill, charge, sqDelta, ite_eq_left_iff.mpr (fun hn => (hn hu).elim), sqCast_sub,
    Nat.cast_pow, Nat.cast_ofNat, ← sub_div]
  have ht : 0 < 1 - (sqThreshold p : ℚ) / p := sub_pos.mpr ((div_lt_one hp).mpr hq)
  have he : max 0 (((2 : ℚ)^k - sqThreshold p) / p) =
      max 0 ((2 : ℚ)^k - sqThreshold p) / p := by
    rcases le_total ((2 : ℚ)^k - sqThreshold p) 0 with hz | hz
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hz hp.le), max_eq_left hz, zero_div]
    rw [max_eq_right (div_nonneg hz hp.le), max_eq_right hz]
  rw [he]
  field_simp

theorem sqProb_small {p : ℕ} (h : 3 ≤ p) (hu : p ≤ 512) :
    sqProb p = 1 / (p - (sqThreshold p : ℚ)) := by
  have hp : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  simp [sqProb, sqDelta, hu, sub_mul, div_mul_cancel₀ _ hp.ne']

theorem sqExact (ps : List ℕ) (hp : ∀ p ∈ ps, 3 ≤ p ∧ p ≤ 512) (k : ℕ) :
    sqPrice sqTail ps k = (sqNum ps k : ℚ) / sqDen ps := by
  induction ps generalizing k with
  | nil =>
    simp only [sqPrice, sqTail, sqNum, sqDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  | cons p ps ih =>
    obtain ⟨hl,hu⟩ := hp p (by simp)
    have ht := fun q (hq : q ∈ ps) => hp q (List.mem_cons_of_mem _ hq)
    have hn : (0 : ℚ) < sqDen ps := Nat.cast_pos.mpr (sqDen_pos ps (fun q hq => (ht q hq).1))
    have hd := sqThreshold_lt hl
    have hd' : 0 < (p : ℚ) - sqThreshold p := sub_pos.mpr (Nat.cast_lt.mpr hd)
    rw [sqPrice, sqStep, ih ht k, ih ht (k+1), sqBill_small hl hu, sqProb_small hl hu,
      sqNum, sqDen, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ p - sqThreshold p from by omega), Nat.cast_one, Nat.cast_sub hd.le,
      Nat.cast_mul]
    field_simp
    ring

theorem sqExactCheck : sqNum sqSeq 0 * 1000000000000 < sqDen sqSeq * 972419735018 := by
  decide +kernel

theorem sqPrice_lt_one (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ 3 ≤ p) : sqPrice (fun _ => 0) ps 0 < 1 := by
  have hh (p : ℕ) (h : p ∈ ps) : Nat.Prime p ∧ (p ∈ sqSeq ∨ 513 ≤ p) := by
    obtain ⟨pp,hl⟩ := hp p h
    exact ⟨pp, or_iff_not_imp_right.mpr fun hu => sqSeq_mem pp hl (by omega)⟩
  apply lt_of_le_of_lt (sqPrice_prefix_le _ sqSeq_sorted (fun _ h => sqSeq_bounds h) ps hs hh 0)
  rw [sqExact sqSeq (fun _ h => sqSeq_bounds h)]
  have he : (0 : ℚ) < sqDen sqSeq :=
    Nat.cast_pos.mpr (sqDen_pos _ (fun _ h => (sqSeq_bounds h).1))
  rw [div_lt_iff₀ he, one_mul]
  have hc := (Nat.cast_lt (α := ℚ)).mpr sqExactCheck
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hc
  linarith only [hc, he]

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.sqThreshold_lt
#print axioms OddCoveringSystemsDistortion.sqDen_pos
#print axioms OddCoveringSystemsDistortion.sqCast_sub
#print axioms OddCoveringSystemsDistortion.sqBill_small
#print axioms OddCoveringSystemsDistortion.sqProb_small
#print axioms OddCoveringSystemsDistortion.sqExact
#print axioms OddCoveringSystemsDistortion.sqExactCheck
#print axioms OddCoveringSystemsDistortion.sqPrice_lt_one
