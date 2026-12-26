import TwistCompatibility.Elliptic.Analytic.MixedSelection

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

open Mixed Module

variable {V : Type} [AddCommGroup V] [Module F V]
    {B₀ W : Submodule F V} {S : Finset ℕ} {X E : ℝ}

def splitSign (D : ℕ → Prop) (φ : ℕ → Dual F V) (x : W) (q : ℕ) : ℝ :=
  if x = 0 then 0 else if D q then (Mixed.sign (φ q) x : ℝ) else 0

/-- A separate estimate for nonrational section elements. Here D denotes
splitting in the quadratic field. It is applied before any old-label restriction. -/
def SignEstimate (hs : OddSupport S) (D : ℕ → Prop) (φ : ℕ → Dual F V)
    (W : Submodule F V) (X E : ℝ) : Prop :=
  ∀ x : W, x ≠ 0 → ∀ ψ : Spectrum S,
    ‖testSum X (fun q => liftChar hs ψ q * (splitSign D φ x q : ℂ))‖ ≤ E

def signSum (hs : OddSupport S) (a : Label S) (D : ℕ → Prop) (φ : ℕ → Dual F V)
    (X : ℝ) (x : W) : ℝ :=
  ∑ q ∈ window X, if matchesClass hs a q then splitSign D φ x q * Real.log q else 0

theorem signSum_bound (hs : OddSupport S) (a : Label S) (D : ℕ → Prop) (φ : ℕ → Dual F V)
    (he : 0 ≤ E) (ha : SignEstimate hs D φ W X E) (x : W) :
    |signSum hs a D φ X x| ≤ E := by
  by_cases hx : x = 0
  · simpa [signSum, splitSign, hx] using he
  have hc := class_estimate (X := X) (E := E) hs a (fun q => splitSign D φ x q) 0 (by
    intro ψ
    simpa only [ite_self, sub_zero] using ha x hx ψ)
  have eq : classSum hs a X (fun q => splitSign D φ x q) = (signSum hs a D φ X x : ℂ) := by
    unfold classSum testSum signSum
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro q _
    by_cases hm : matchesClass hs a q <;> simp [hm]
  rwa [eq, zero_div, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hc

variable [FiniteDimensional F V] [Fintype W]

theorem centered_sign (hc : IsCompl B₀ W) (D : ℕ → Prop) (φ : ℕ → Dual F V)
    (q : ℕ) (hd : D q) (hr : (φ q).domRestrict B₀ = 0) :
    (if φ q ≠ 0 then (1 : ℝ) else 0) - (1 - (2 ^ h B₀ : ℝ)⁻¹) =
      -(2 ^ h B₀ : ℝ)⁻¹ * ∑ x : W, splitSign D φ x q := by
  have he := ell_average hc (φ q) hr
  simp only [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at he
  have he' := congrArg (fun y : ℚ => (y : ℝ)) he
  push_cast at he'
  have eq (x : W) : splitSign D φ x q =
      (Mixed.sign (φ q) x : ℝ) - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · simp [splitSign, hx, Mixed.sign]
    simp [splitSign, hx, hd]
  simp only [eq, sum_sub_distrib, Fintype.sum_ite_eq']
  by_cases hq : φ q = 0 <;> simp only [hq, ne_eq, not_true_eq_false, ite_false, ite_true,
    not_false_eq_true] at he' ⊢ <;> linarith

theorem centered_weight (hc : IsCompl B₀ W) (hs : OddSupport S) (a : Label S)
    (D : ℕ → Prop) (φ : ℕ → Dual F V)
    (hr : ∀ q ∈ window X, matchesClass hs a q → (φ q).domRestrict B₀ = 0)
    (hd : ∀ q ∈ window X, matchesClass hs a q → D q) :
    logWeight X (fun q => matchesClass hs a q ∧ φ q ≠ 0) -
      logWeight X (matchesClass hs a) * (1 - (2 ^ h B₀ : ℝ)⁻¹) =
      -(2 ^ h B₀ : ℝ)⁻¹ * ∑ x : W, signSum hs a D φ X x := by
  unfold logWeight signSum
  rw [sum_comm (s := univ), sum_mul, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro q hq
  by_cases hm : matchesClass hs a q
  · simp only [hm, true_and, ite_true, ← sum_mul, ← mul_assoc]
    rw [← centered_sign hc D φ q (hd q hq hm) (hr q hq hm)]
    split <;> ring
  simp [hm]

theorem split_error (hc : IsCompl B₀ W) (hs : OddSupport S) (a : Label S)
    (D : ℕ → Prop) (φ : ℕ → Dual F V)
    (hr : ∀ q ∈ window X, matchesClass hs a q → (φ q).domRestrict B₀ = 0)
    (hd : ∀ q ∈ window X, matchesClass hs a q → D q)
    (he : 0 ≤ E) (ha : SignEstimate hs D φ W X E) :
    |logWeight X (fun q => matchesClass hs a q ∧ φ q ≠ 0) -
      logWeight X (matchesClass hs a) * (1 - (2 ^ h B₀ : ℝ)⁻¹)| ≤ E := by
  rw [centered_weight hc hs a D φ hr hd, abs_mul, abs_neg, abs_of_nonneg (by positivity :
    0 ≤ (2 ^ h B₀ : ℝ)⁻¹)]
  calc
    _ ≤ (2 ^ h B₀ : ℝ)⁻¹ * ∑ _x : W, E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun x _ => signSum_bound hs a D φ he ha x)
    _ = E := by
      rw [sum_const, card_univ, Module.card_eq_pow_finrank (K := F), (section_rank hc).1,
        ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]

end TwistCompatibility.Elliptic.Analytic
