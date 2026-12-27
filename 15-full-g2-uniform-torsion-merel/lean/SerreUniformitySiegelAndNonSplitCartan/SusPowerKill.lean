import SerreUniformitySiegelAndNonSplitCartan.SusGPrimeGap
import SerreUniformitySiegelAndNonSplitCartan.SusGReduction
import SerreUniformitySiegelAndNonSplitCartan.SusGBinomial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Adelic

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

/-- A principal congruence element at positive depth gains one level under
the q-th power. This part needs no lower bound on the prime. -/
theorem congruenceStep {R : Type*} [Ring R] {q n : ℕ} (hn : 1 ≤ n) {z : R}
    (hz : (q : R)^n ∣ z) : (q : R)^(n+1) ∣ (z+1)^q - 1 := by
  rw [(Commute.one_right z).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i _
  cases i with
  | zero =>
    rw [zero_add, pow_one, Nat.choose_one_right]
    exact centralDvdMul hz (by rw [pow_one])
  | succ j =>
    have hs : (q : R)^(n+n) ∣ z^2 := by rw [sq]; exact centralDvdMul hz hz
    apply dvd_mul_of_dvd_left
    exact dvd_trans (pow_dvd_pow (q : R) (show n+1 ≤ n+n by omega))
      (dvd_trans hs (pow_dvd_pow z (by omega)))

theorem congruenceDepth {R : Type*} [Ring R] {q : ℕ} {x : R}
    (hx : (q : R) ∣ x - 1) (i : ℕ) : (q : R)^(i+1) ∣ x^(q^i) - 1 := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    have step := congruenceStep (Nat.succ_pos i) ih
    rw [sub_add_cancel, ← pow_mul, ← pow_succ] at step
    exact step

/-- The residual group order times q to the power k−1 annihilates
the full group at level q^k, including the dyadic case. -/
theorem primePowerExponent {q : ℕ} [Fact q.Prime] {k : ℕ} (hk : 1 ≤ k)
    (x : SL(2, ZMod (q ^ k))) :
    x ^ (Nat.card SL(2, ZMod q) * q^(k-1)) = 1 := by
  let hq := dvd_pow_self q (show k ≠ 0 by omega)
  let f : SL(2, ZMod (q ^ k)) →* SL(2, ZMod q) :=
    SpecialLinearGroup.map (ZMod.castHom hq (ZMod q))
  have he : f (x ^ Nat.card SL(2, ZMod q)) = f 1 := by
    rw [map_pow, map_one, pow_card_eq_one']
  have hd := congruenceDepth (liftedDifference hq he) (k-1)
  rw [Nat.sub_add_cancel hk, ← Nat.cast_pow, CharP.cast_eq_zero _ (q ^ k),
    zero_dvd_iff, sub_eq_zero] at hd
  rw [pow_mul]
  exact Subtype.ext hd

theorem smallerExponent {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 5 ≤ p) (hq : q < p) (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, p.Coprime n ∧ ∀ x : SL(2, ZMod (q ^ k)), x ^ n = 1 := by
  refine ⟨Nat.card SL(2, ZMod q) * q^(k-1), ?_, primePowerExponent hk⟩
  have aux : ∀ n : ℕ, 0 < n → n < p → p.Coprime n :=
    fun _ hn hl => (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hl)
  have h₂ := (Fact.out : q.Prime).two_le
  apply Nat.Coprime.mul_right _ ((aux q (by omega) hq).pow_right _)
  by_cases big : 5 ≤ q
  · exact earlierCardCoprime big hq
  have gap : q + 1 < p := by
    have hn : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ (Fact.out : q.Prime))
    omega
  have fac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, sq]
    omega
  rw [slCard q, fac, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨aux q (by omega) hq, aux _ (by omega) (by omega), aux _ (by omega) gap⟩

end SerreUniformitySiegelAndNonSplitCartan.Adelic
