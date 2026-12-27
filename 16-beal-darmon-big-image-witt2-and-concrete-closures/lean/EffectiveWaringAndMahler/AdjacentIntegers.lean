import Mathlib
import EffectiveWaringAndMahler.MahlerDistance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.AdjacentIntegers

theorem decomposeRatio (k : ℕ) :
    (3/2:ℝ)^k = PowerLists.whole k + (PowerLists.residue k : ℝ) / 2^k := by
  have he : (2:ℝ)^k * PowerLists.whole k + PowerLists.residue k = 3^k := by
    exact_mod_cast (Nat.div_add_mod (3^k) (2^k))
  rw [div_pow]
  field_simp
  linarith

theorem nearestInteger {k : ℕ} (hk : 1 ≤ k) (z : ℤ) :
    MahlerDistance.nearDistance k ≤ |(3/2:ℝ)^k-z| := by
  obtain ⟨_,_,hb,_⟩ := PowerLists.divisionData hk
  rw [decomposeRatio]
  unfold MahlerDistance.nearDistance
  rcases (show z ≤ (PowerLists.whole k : ℤ) ∨ (PowerLists.whole k : ℤ)+1 ≤ z by omega)
    with h | h
  · apply le_trans _ (le_abs_self _)
    have hl : (z:ℝ) ≤ PowerLists.whole k := by exact_mod_cast h
    have hm : ((min (PowerLists.residue k) (2^k-PowerLists.residue k) : ℕ) : ℝ) / 2^k ≤
        (PowerLists.residue k:ℝ) / 2^k :=
      div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by positivity)
    linarith
  · apply le_trans _ (neg_le_abs _)
    have hl : (PowerLists.whole k:ℝ)+1 ≤ z := by exact_mod_cast h
    have hm : ((min (PowerLists.residue k) (2^k-PowerLists.residue k) : ℕ) : ℝ) / 2^k ≤
        ((2^k-PowerLists.residue k : ℕ):ℝ) / 2^k :=
      div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by positivity)
    rw [Nat.cast_sub hb.le,Nat.cast_pow,Nat.cast_ofNat,sub_div,
      div_self (by positivity)] at hm
    linarith

theorem distanceAttained {k : ℕ} (hk : 1 ≤ k) :
    ∃ z : ℤ, |(3/2:ℝ)^k-z| = MahlerDistance.nearDistance k := by
  obtain ⟨_,_,hb,_⟩ := PowerLists.divisionData hk
  unfold MahlerDistance.nearDistance
  rcases le_total (PowerLists.residue k) (2^k-PowerLists.residue k) with h|h
  · refine ⟨PowerLists.whole k,?_⟩
    rw [decomposeRatio,min_eq_left h,Int.cast_natCast,add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
  · refine ⟨(PowerLists.whole k : ℤ)+1,?_⟩
    rw [decomposeRatio,min_eq_right h,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Nat.cast_sub hb.le,Nat.cast_pow,Nat.cast_ofNat,sub_div,div_self (by positivity)]
    have ht : (PowerLists.residue k:ℝ)/2^k < 1 := (div_lt_one (by positivity)).mpr
      (by exact_mod_cast hb)
    rw [abs_of_neg (by linarith)]
    ring

theorem failedCost {k t d : ℕ} (ht : t ≤ PowerLists.whole k + 1)
    (hd : d ≤ PowerLists.whole k + 1) :
    (6:ℝ)*t*d ≤ 24*(9/4:ℝ)^k := by
  have hu : (PowerLists.whole k : ℝ) ≤ (3/2:ℝ)^k := by
    rw [decomposeRatio]
    exact le_add_of_nonneg_right (by positivity)
  have hq : (PowerLists.whole k : ℝ)+1 ≤ 2*(3/2:ℝ)^k := by
    linarith [show (1:ℝ) ≤ (3/2:ℝ)^k from one_le_pow₀ (by norm_num)]
  have ht' : (t:ℝ) ≤ 2*(3/2:ℝ)^k := le_trans (by exact_mod_cast ht) hq
  have hd' : (d:ℝ) ≤ 2*(3/2:ℝ)^k := le_trans (by exact_mod_cast hd) hq
  calc
    _ ≤ 6*(2*(3/2:ℝ)^k)*(2*(3/2:ℝ)^k) := by gcongr
    _ = _ := by
      rw [show (9/4:ℝ) = (3/2)*(3/2) by norm_num, mul_pow]
      ring

end EffectiveWaringAndMahler.AdjacentIntegers

#print axioms EffectiveWaringAndMahler.AdjacentIntegers.decomposeRatio
#print axioms EffectiveWaringAndMahler.AdjacentIntegers.nearestInteger
#print axioms EffectiveWaringAndMahler.AdjacentIntegers.distanceAttained
#print axioms EffectiveWaringAndMahler.AdjacentIntegers.failedCost
