import Mathlib
import EffectiveHallPillaiAndIntegralCurves.RadicalDescent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveHallPillaiAndIntegralCurves.WeightedGaps

local notation "ℒ" => RadicalDescent.L

theorem valuation {A B x y : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hx : 0 < x) (hy : 0 < y) (m n p : ℕ) :
    ((A*x^m).gcd (B*y^n)).factorization p =
      min (A.factorization p + m*x.factorization p)
          (B.factorization p + n*y.factorization p) := by
  rw [Nat.factorization_gcd (by positivity) (by positivity), Finsupp.inf_apply,
    Nat.factorization_mul hA.ne' (by positivity), Nat.factorization_mul hB.ne' (by positivity),
    Nat.factorization_pow, Nat.factorization_pow]
  simp

theorem commonPower (A B x y m n : ℕ) :
    x.gcd y ^ min m n ∣ (A*x^m).gcd (B*y^n) := by
  apply Nat.dvd_gcd
  · apply dvd_mul_of_dvd_right
    exact (Nat.pow_dvd_pow _ (min_le_left m n)).trans
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) m)
  · apply dvd_mul_of_dvd_right
    exact (Nat.pow_dvd_pow _ (min_le_right m n)).trans
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) n)

theorem support (A B x y m n p : ℕ) (hp : p.Prime)
    (h : p ∣ A*x^m ∨ p ∣ B*y^n) : p ∣ A*B*x.lcm y := by
  rw [hp.dvd_mul, hp.dvd_mul] at h ⊢
  rcases h with (a | a) | (b | b)
  · exact Or.inl (Or.inl a)
  · exact Or.inr ((hp.dvd_of_dvd_pow a).trans (Nat.dvd_lcm_left x y))
  · exact Or.inl (Or.inr b)
  · exact Or.inr ((hp.dvd_of_dvd_pow b).trans (Nat.dvd_lcm_right x y))

theorem ordered (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {u v d R : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (hr : 0 < R)
    (hs : u+d=v ∨ v+d=u ∨ max u v ≤ d)
    (hp : ∀ p : ℕ, p.Prime → p ∣ u ∨ p ∣ v → p ∣ R) :
    (1-e)*ℒ (max u v) ≤ ℒ (Interfaces.threshold e) + ℒ R + ℒ d := by
  have h : ℒ (max u v) ≤ ℒ (Interfaces.threshold e) + (1+e)*(ℒ R + ℒ d) := by
    rcases hs with h | h | h
    · rw [max_eq_right (by omega : u ≤ v)]
      exact (le_add_of_nonneg_right (mul_nonneg he.le (RadicalDescent.nonneg _))).trans
        (RadicalDescent.gap abc he hu hd h hr hp)
    · rw [max_eq_left (by omega : v ≤ u)]
      exact (le_add_of_nonneg_right (mul_nonneg he.le (RadicalDescent.nonneg _))).trans
        (RadicalDescent.gap abc he hv hd h hr (fun p pr q => hp p pr q.symm))
    · have hm := RadicalDescent.mono (lt_of_lt_of_le hu (le_max_left u v)) h
      nlinarith [RadicalDescent.nonneg (Interfaces.threshold e), RadicalDescent.nonneg R,
        RadicalDescent.nonneg d]
  have hz := RadicalDescent.nonneg (Interfaces.threshold e)
  nlinarith [mul_nonneg he.le (RadicalDescent.nonneg (max u v))]

theorem baseCost {x m H : ℕ} (hx : 0 < x) (hm : 0 < m) (h : x^m ≤ H) :
    ℒ x ≤ (m : ℝ)⁻¹ * ℒ H := by
  rw [le_inv_mul_iff₀ (by positivity), ← RadicalDescent.power]
  exact RadicalDescent.mono (by positivity) h

theorem weighted (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {A B x y m n d : ℕ} (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) (hy : 0 < y)
    (hm : 0 < m) (hn : 0 < n) (hd : 0 < d)
    (hs : A*x^m+d=B*y^n ∨ B*y^n+d=A*x^m ∨ max (A*x^m) (B*y^n) ≤ d) :
    (1-(m:ℝ)⁻¹-(n:ℝ)⁻¹-e)*ℒ (max (A*x^m) (B*y^n)) + ℒ (x.gcd y) ≤
    ℒ (Interfaces.threshold e) + ℒ A + ℒ B + ℒ d := by
  have hl := Nat.lcm_pos hx hy
  have h := ordered abc he (by positivity) (by positivity) hd
    (Nat.mul_pos (Nat.mul_pos hA hB) hl) hs (support _ _ _ _ _ _)
  rw [RadicalDescent.product (Nat.mul_pos hA hB) hl, RadicalDescent.product hA hB] at h
  have hg := RadicalDescent.product (Nat.gcd_pos_of_pos_left y hx) hl
  rw [Nat.gcd_mul_lcm, RadicalDescent.product hx hy] at hg
  have l := baseCost hx hm ((Nat.le_mul_of_pos_left _ hA).trans
    (le_max_left (A*x^m) (B*y^n)))
  have r := baseCost hy hn ((Nat.le_mul_of_pos_left _ hB).trans
    (le_max_right (A*x^m) (B*y^n)))
  linarith

theorem signs (a b : ℤ) :
    a.natAbs + (a-b).natAbs = b.natAbs ∨ b.natAbs + (a-b).natAbs = a.natAbs ∨
      max a.natAbs b.natAbs ≤ (a-b).natAbs := by omega

theorem integerGap (abc : Interfaces.EffectiveABC) {e : ℝ} (he : 0 < e)
    {A B x y : ℤ} {m n : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 0 < m) (hn : 0 < n) (hd : A*x^m ≠ B*y^n) :
    (1-(m:ℝ)⁻¹-(n:ℝ)⁻¹-e)*ℒ (max (A*x^m).natAbs (B*y^n).natAbs) +
      ℒ (x.natAbs.gcd y.natAbs) ≤
    ℒ (Interfaces.threshold e) + ℒ A.natAbs + ℒ B.natAbs + ℒ (A*x^m-B*y^n).natAbs := by
  have hs := signs (A*x^m) (B*y^n)
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hs ⊢
  exact weighted abc he (Int.natAbs_pos.mpr hA) (Int.natAbs_pos.mpr hB)
    (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy) hm hn
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr hd)) hs

end EffectiveHallPillaiAndIntegralCurves.WeightedGaps

#print axioms EffectiveHallPillaiAndIntegralCurves.WeightedGaps.valuation
#print axioms EffectiveHallPillaiAndIntegralCurves.WeightedGaps.commonPower
#print axioms EffectiveHallPillaiAndIntegralCurves.WeightedGaps.support
#print axioms EffectiveHallPillaiAndIntegralCurves.WeightedGaps.ordered
#print axioms EffectiveHallPillaiAndIntegralCurves.WeightedGaps.baseCost
#print axioms EffectiveHallPillaiAndIntegralCurves.WeightedGaps.weighted
#print axioms EffectiveHallPillaiAndIntegralCurves.WeightedGaps.signs
#print axioms EffectiveHallPillaiAndIntegralCurves.WeightedGaps.integerGap
