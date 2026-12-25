import AlgebraicLifting.OddTensor.LinearDensity

/-! # Subexponential growth from the elementary chart counts -/
noncomputable section
namespace AlgebraicLifting.OddTensor
open Asymptotics Filter MvPolynomial

theorem chooseExponent {b : ℝ} (hb : 1 < b) (m r : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (↑(1 + m * (k*r) : ℕ) : ℝ) < b^k := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 hb).const_mul_left
    (1 + (m : ℝ) * r)
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (h.def (show (0 : ℝ) < 1/2 by norm_num))).exists
  have hb' : 0 < b := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_one] at he
  refine ⟨k,hk,?_⟩
  push_cast
  have hreal : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith only [hreal, he, pow_pos hb' k]

theorem subexpOfCharts (N : ℕ → ℕ) (m r q : ℕ) (hq : 0 < q)
    (h : ∀ k : ℕ, 0 < k → ∀ n, N n ^ k ≤
      ∑ i : Fin (k*r+1), rowCost n (q ^ k) m 1 i)
    {b : ℝ} (hb : 1 < b) :
    (fun n => (N n : ℝ)) =o[atTop] (fun n : ℕ => b ^ n) := by
  obtain ⟨k,hk,hb'⟩ := chooseExponent hb m r
  let a := 1 + m * (k*r)
  let C := (k*r+1) * (q^k)^(k*r)
  have ha : 0 < (a : ℝ) := by unfold a; positivity
  have hbase : 1 < b^k / (a : ℝ) := (one_lt_div ha).mpr hb'
  have ho := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (k*r) hbase).const_mul_left
    (C : ℝ)
  apply isLittleO_iff.mpr
  intro c hc
  have hb₀ : 0 < b := by linarith
  filter_upwards [ho.def (pow_pos hc k),eventually_ge_atTop (1 : ℕ)] with n he hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at he ⊢
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  have hh : N n ^ k ≤ C * n^(k*r) * a^n :=
    (h k hk n).trans (rowCost_sum_bound hn (pow_pos hq k) m (k*r))
  refine (show (N n : ℝ)^k ≤ (C : ℝ) * n^(k*r) * (a : ℝ)^n by exact_mod_cast hh).trans ?_
  rw [mul_pow,pow_right_comm b n k]
  rw [div_pow, ← mul_div_assoc] at he
  exact (le_div_iff₀ (pow_pos ha n)).mp he

variable {K : Type} [Field K] [Finite K] {p m : ℕ} [Fact p.Prime] [CharP K p]
    {B : ℕ → Type} [∀ n, Fintype (B n)]

/-- The column alphabet may grow arbitrarily. Both m and r are fixed. -/
theorem affineSubexp (M : ∀ n, Matrix (Fin n) (B n) (MvPolynomial (Fin n) K))
    (hd : ∀ n i j, (M n i j).totalDegree ≤ 1)
    (hm : p ∣ m) (hp : 0 < m) (hl : ∀ n, GeometricLaw (M n) m) (r : ℕ)
    {b : ℝ} (hb : 1 < b) :
    (fun n => (Nat.card (LowRank (M n) r) : ℝ)) =o[atTop] (fun n : ℕ => b ^ n) := by
  refine subexpOfCharts _ m r (Nat.card K) Nat.card_pos ?_ hb
  intro k hk n
  simpa only [Fintype.card_fin] using affinePower (M n) (hd n) hm hp (hl n) hk r

theorem affineDensityZero (M : ∀ n, Matrix (Fin n) (B n) (MvPolynomial (Fin n) K))
    (hd : ∀ n i j, (M n i j).totalDegree ≤ 1)
    (hm : p ∣ m) (hp : 0 < m) (hl : ∀ n, GeometricLaw (M n) m) (r : ℕ) :
    (fun n => (Nat.card (LowRank (M n) r) : ℝ)) =o[atTop]
      (fun n : ℕ => (Nat.card K : ℝ) ^ n) :=
  affineSubexp M hd hm hp hl r (by exact_mod_cast (Finite.one_lt_card (α := K)))

end AlgebraicLifting.OddTensor
