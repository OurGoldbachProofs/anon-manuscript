module

public import CharTwoPadicLittlewoodNumberWalls.PlwContinued
public import CharTwoPadicLittlewoodNumberWalls.PlwSquare
public import CharTwoPadicLittlewoodNumberWalls.PlwTransferNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]

noncomputable section

def series (S : ℕ → K) := fractionalSeries (substituted Polynomial.X (by simp) S)

theorem series_deep (S : ℕ → K) : Deep (series S) 1 := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro z hz
  have h := WithTop.coe_lt_coe.mp hz
  exact fractional_nonpos _ (by omega)

theorem ordinary_test (x : HahnSeries ℤ K) (B : ℕ) :
    Ordinary x B ↔ ∀ Q : Polynomial K, Q ≠ 0 →
      ∃ n < Q.natDegree + B, (atInfinity Q * x).coeff (n+1 : ℤ) ≠ 0 := by
  constructor
  · intro h Q hq
    by_contra! hz
    apply h Q (whole (atInfinity Q * x)) hq
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro z hlt
    have hd := WithTop.coe_lt_coe.mp hlt
    by_cases he : z ≤ 0
    · exact (deep_remainder _).vanish (by omega)
    rw [HahnSeries.coeff_sub, poly_positive_zero _ _ (by omega), sub_zero]
    have hn := hz (z.toNat-1) (by omega)
    rwa [show ((z.toNat-1 : ℕ) : ℤ)+1 = z by omega] at hn
  · intro h Q X hq hd
    obtain ⟨n,hn,hh⟩ := h Q hq
    have e := hd.vanish (show (n : ℤ)+1 < _ by omega)
    rw [HahnSeries.coeff_sub, poly_positive_zero _ _ (by omega), sub_zero] at e
    exact hh e

theorem shift_evaluate (S : ℕ → K) (s : ℕ) (Q : Polynomial K) :
    substituted Polynomial.X (by simp) S (Polynomial.X ^ s * Q) =
    substituted Polynomial.X (by simp) (fun i => S (s+i)) Q := by
  induction s generalizing S with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, shifted_residue, ih]
    simp only [Nat.succ_add, Nat.add_succ]

theorem bounded_iff_digits (S : ℕ → K) (B : ℕ) :
    Bounded S B ↔ ∀ s : ℕ, DigitsBounded (series (fun n => S (s+n))) B := by
  have he := transfer_exact Polynomial.X (by simp) S B
  simp only [Polynomial.natDegree_X, Nat.div_one] at he
  rw [← he]
  unfold PBounded
  apply forall_congr'
  intro s
  rw [← continued_iff (series_deep _), ordinary_test]
  simp only [series, fractional_multiply, mul_assoc, shift_evaluate]

theorem digit_wall_iff (S : ℤ → K) {B : ℕ} (hB : 0 < B) :
    (∀ s : ℕ, DigitsBounded (series (tailAt S s)) B) ↔
    ∀ s d : ℕ, ¬ Square S s d B := by
  rw [← bounded_iff_squares hB, bounded_iff_digits]
  simp only [tailAt, Nat.cast_add, zero_add]
  rfl

end
end Plw
