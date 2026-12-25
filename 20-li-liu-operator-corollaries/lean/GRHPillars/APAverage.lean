module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.APProjection

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset ArithmeticFunction
open scoped Classical

/-- Positive moduli have a nonempty set of reduced representatives, even for q=1. -/
theorem reduced_nonempty (q : ℕ) (hq : 0 < q) :
    ((range q).filter fun c => c.Coprime q).Nonempty := by
  refine ⟨1 % q, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩⟩
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  simp

/-- Maximum over the reduced classes, with a conventional value at q=0. -/
def maxProgressionError (x q : ℕ) : ℝ :=
  if hq : 0 < q then
    ((range q).filter fun c => c.Coprime q).sup' (reduced_nonempty q hq)
      fun c => |progressionMass q c x - (x : ℝ) / q.totient|
  else 0

theorem le_maxProgressionError {x q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) :
    |progressionMass q c x - (x : ℝ) / q.totient| ≤ maxProgressionError x q := by
  have hm : c % q ∈ (range q).filter fun a => a.Coprime q := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  rw [maxProgressionError, dite_eq_left hq]
  simpa only [progressionMass, Nat.mod_mod] using
    (le_sup' (fun a => |progressionMass q a x - (x : ℝ) / q.totient|) hm)

theorem maxProgressionError_le {x q : ℕ} (hq : 0 < q) {M : ℝ} :
    maxProgressionError x q ≤ M ↔
      ∀ c : ℕ, c.Coprime q → |progressionMass q c x - (x : ℝ) / q.totient| ≤ M := by
  refine ⟨fun h _ hc => (le_maxProgressionError hq hc).trans h, ?_⟩
  intro h
  rw [maxProgressionError, dite_eq_left hq, sup'_le_iff]
  exact fun c hc => h c (mem_filter.mp hc).2

/-- Summing the pointwise error costs one factor Q. The estimate also allows Q=0. -/
theorem bombieriVinogradov {D : ℝ} (h : CharacterBound D) (x Q : ℕ)
    (hx : 4 ≤ x) (hQ : Q ≤ x) :
    ∑ q ∈ Icc 1 Q, maxProgressionError x q ≤
      D * Real.sqrt x * Q * Real.log (3 * (x : ℝ)) ^ 2 := by
  refine (sum_le_card_nsmul _ _ (D * Real.sqrt x * Real.log (3 * (x : ℝ)) ^ 2) ?_).trans ?_
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_Icc.mp hq
    exact (maxProgressionError_le h1).mpr fun c hc => psi_ap h x q c hx h1 (h2.trans hQ) hc
  · rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem bombieriVinogradov_log {D : ℝ} (h : CharacterBound D) (hd : 0 < D)
    (x Q : ℕ) (A : ℝ) (hx : 4 ≤ x) (hQ : Q ≤ x)
    (hQA : (Q : ℝ) ≤ Real.sqrt x / Real.log (3 * (x : ℝ)) ^ A) :
    ∑ q ∈ Icc 1 Q, maxProgressionError x q ≤
      D * x / Real.log (3 * (x : ℝ)) ^ (A - 2) := by
  have hxr : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hL : 0 < Real.log (3 * (x : ℝ)) := Real.log_pos (by linarith)
  refine (bombieriVinogradov h x Q hx hQ).trans ?_
  calc
    _ ≤ D * Real.sqrt x * (Real.sqrt x / Real.log (3 * (x : ℝ)) ^ A) *
        Real.log (3 * (x : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [Real.rpow_sub hL, Real.rpow_two, div_div_eq_mul_div,
        ← mul_div_assoc, mul_assoc D, Real.mul_self_sqrt (Nat.cast_nonneg x)]
      ring

/-- The level one-half cutoff uses the integer part of the prescribed real scale. -/
theorem bombieriVinogradov_half {D : ℝ} (h : CharacterBound D) (hd : 0 < D)
    (x : ℕ) (A : ℝ) (hx : 4 ≤ x) (hA : 0 ≤ A) :
    ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log (3 * (x : ℝ)) ^ A⌋₊, maxProgressionError x q ≤
      D * x / Real.log (3 * (x : ℝ)) ^ (A - 2) := by
  have hxr : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hL := one_le_log (show 4 ≤ 3 * (x : ℝ) by linarith)
  have hpow := Real.one_le_rpow hL hA
  have hpos : 0 < Real.log (3 * (x : ℝ)) ^ A := lt_of_lt_of_le zero_lt_one hpow
  have hfloor := Nat.floor_le (show 0 ≤ Real.sqrt x / Real.log (3 * (x : ℝ)) ^ A by positivity)
  refine bombieriVinogradov_log h hd x _ A hx ?_ hfloor
  apply Nat.cast_le (α := ℝ) |>.mp
  exact hfloor.trans ((div_le_self (Real.sqrt_nonneg _) hpow).trans
    (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩))

end
end GRHPillars
