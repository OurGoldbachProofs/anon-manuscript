module
public import LehmerHedgehogAndHankelSystems.LhhHankel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open Finset PowerSeries

/-- Logarithm of the part of m supported away from S. -/
noncomputable def outsideLog (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors \ S, (m.factorization p : ℝ) * Real.log p

lemma outsideLog_nonneg (S : Finset ℕ) (m : ℕ) : 0 ≤ outsideLog S m := by
  apply sum_nonneg
  intro p hp
  have h := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast h.one_le))

lemma split_prime_log (S : Finset ℕ) {m : ℕ} (hm : m ≠ 0) :
    Real.log m = outsideLog S m + ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p := by
  have hprod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm
  have hu : (S ∪ m.primeFactors) \ S = m.primeFactors \ S := by
    ext
    simp only [mem_sdiff, mem_union]
    tauto
  unfold outsideLog
  rw [hprod, Real.log_prod, ← hu, sum_sdiff subset_union_left]
  · simp_rw [Real.log_pow]
    apply sum_subset subset_union_right
    intro p _ hp
    rw [← Nat.support_factorization] at hp
    rw [Finsupp.notMem_support_iff.mp hp, Nat.cast_zero, zero_mul]
  · exact fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- Product formula split at a finite set of primes. Both omitted parts
are evaluated at d itself, so their support may vary with the determinant. -/
theorem rational_balance {d : ℚ} (hd : d ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) :
    -Real.log |(d : ℝ)| + (∑ p ∈ S, (padicValRat p d : ℝ) * Real.log p) -
      outsideLog S d.den = -outsideLog S d.num.natAbs := by
  have hnum := Rat.num_ne_zero.mpr hd
  have hsum : (∑ p ∈ S, (padicValRat p d : ℝ) * Real.log p) =
      (∑ p ∈ S, (d.num.natAbs.factorization p : ℝ) * Real.log p) -
      (∑ p ∈ S, (d.den.factorization p : ℝ) * Real.log p) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    rw [Nat.factorization_def _ (hS p hp), Nat.factorization_def _ (hS p hp),
      padicValRat_def, padicValInt, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_mul]
  have hn : Real.log (d.num : ℝ) = Real.log (d.num.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Real.log_abs]
  rw [hsum, Real.log_abs, Rat.cast_def, Real.log_div (Int.cast_ne_zero.mpr hnum)
    (Nat.cast_ne_zero.mpr d.den_ne_zero), hn, split_prime_log S (Int.natAbs_ne_zero.mpr hnum),
    split_prime_log S d.den_ne_zero]
  ring

theorem rational_product_formula {d : ℚ} (hd : d ≠ 0) :
    Real.log |(d : ℝ)| =
      ∑ p ∈ d.num.natAbs.primeFactors ∪ d.den.primeFactors,
        (padicValRat p d : ℝ) * Real.log p := by
  let S := d.num.natAbs.primeFactors ∪ d.den.primeFactors
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp =>
    (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have h := rational_balance hd hS
  have h₁ : d.num.natAbs.primeFactors \ S = ∅ := sdiff_eq_empty_iff_subset.mpr subset_union_left
  have h₂ : d.den.primeFactors \ S = ∅ := sdiff_eq_empty_iff_subset.mpr subset_union_right
  rw [outsideLog, h₂, sum_empty, outsideLog, h₁, sum_empty, neg_zero, sub_zero] at h
  exact neg_add_eq_zero.mp h

/-- Rates are signed savings. At unselected primes only denominators are charged.
Zero determinants do not require any estimate. -/
def HankelRates (f : PowerSeries ℚ) (S : Finset ℕ) (arch off : ℝ) (γ : ℕ → ℝ) : Prop :=
  ∃ r : ℕ, ∀ N ≥ r, let d := (hankel N f).det
    d ≠ 0 →
    arch * (N : ℝ)^2 ≤ -Real.log |(d : ℝ)| ∧
    (∀ p ∈ S, γ p * (N : ℝ)^2 ≤ (padicValRat p d : ℝ) * Real.log p) ∧
    off * (N : ℝ)^2 ≤ -outsideLog S d.den

/-- Positive total savings after including the moving denominator tail. -/
def Budget (f : PowerSeries ℚ) : Prop :=
  ∃ (S : Finset ℕ) (arch off : ℝ) (γ : ℕ → ℝ),
    (∀ p ∈ S, Nat.Prime p) ∧ 0 < arch + (∑ p ∈ S, γ p) + off ∧ HankelRates f S arch off γ

theorem hankel_rate_bound {f : PowerSeries ℚ} (hf : ¬ IsRational f)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {arch off : ℝ} {γ : ℕ → ℝ}
    (hr : HankelRates f S arch off γ) : arch + (∑ p ∈ S, γ p) + off ≤ 0 := by
  obtain ⟨r,h⟩ := hr
  obtain ⟨N,hN,hd⟩ := hankel_nonzero_often hf (r+1)
  obtain ⟨ha,hp,ho⟩ := h N (by omega) hd
  have hfin := sum_le_sum hp
  rw [← sum_mul] at hfin
  have hle := add_le_add (add_le_add ha hfin) ho
  rw [← add_mul, ← add_mul, ← sub_eq_add_neg, rational_balance hd hS] at hle
  have hnonpos := hle.trans (neg_nonpos.mpr (outsideLog_nonneg _ _))
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact nonpos_of_mul_nonpos_left hnonpos (sq_pos_of_pos hn)

/-- The criterion is exact as an existence statement. The reverse implication
uses eventual zero, and supplies no estimates for constructing a budget. -/
theorem budget_iff (f : PowerSeries ℚ) : Budget f ↔ IsRational f := by
  constructor
  · rintro ⟨S,a,b,γ,hS,hpos,hr⟩
    by_contra hf
    exact hpos.not_ge (hankel_rate_bound hf hS hr)
  · intro hf
    obtain ⟨r,h⟩ := (kronecker_iff f).mp hf
    refine ⟨∅,1,0,fun _ => 0,by simp,by simp,r,?_⟩
    exact fun N hN hd => (hd (h N hN)).elim

#print axioms outsideLog_nonneg
#print axioms split_prime_log
#print axioms rational_balance
#print axioms rational_product_formula
#print axioms hankel_rate_bound
#print axioms budget_iff

end LehmerHedgehogAndHankelSystems
