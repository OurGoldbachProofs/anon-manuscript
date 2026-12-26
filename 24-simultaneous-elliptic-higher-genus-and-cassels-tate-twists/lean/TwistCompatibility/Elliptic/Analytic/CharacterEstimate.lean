import TwistCompatibility.Elliptic.Analytic.DirichletGRH
import TwistCompatibility.Elliptic.Analytic.Orthogonality

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

variable {S : Finset ℕ} {X C E : ℝ} {N : ℕ}

def classSum (hs : OddSupport S) (a : Label S) (X : ℝ) (f : ℕ → ℂ) :=
  testSum X (fun q => if matchesClass hs a q then f q else 0)

theorem classSum_one (hs : OddSupport S) (a : Label S) (X : ℝ) :
    classSum hs a X (fun _ => 1) = (logWeight X (matchesClass hs a) : ℂ) := by
  unfold classSum testSum logWeight
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro q _
  by_cases h : matchesClass hs a q <;> simp [h]

theorem expand [Fintype (Spectrum S)] (hs : OddSupport S) (a : Label S)
    (X : ℝ) (f : ℕ → ℂ) :
    classSum hs a X f =
      ∑ ψ : Spectrum S, coefficient a ψ * testSum X (fun q => liftChar hs ψ q * f q) := by
  unfold classSum testSum
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro q _
  simp only [← mul_assoc, ← sum_mul, indicator]
  split <;> simp

theorem class_estimate (hs : OddSupport S) (a : Label S) (f : ℕ → ℂ) (t : ℂ)
    (h : ∀ ψ : Spectrum S,
      ‖testSum X (fun q => liftChar hs ψ q * f q) - (if ψ = 1 then t else 0)‖ ≤ E) :
    ‖classSum hs a X f - t / (4 * 2 ^ S.card)‖ ≤ E := by
  let : Fintype (Spectrum S) := Fintype.ofFinite _
  have he : (∑ ψ : Spectrum S, coefficient a ψ * (if ψ = 1 then t else 0)) =
      t / (4 * 2 ^ S.card) := by
    rw [Fintype.sum_eq_single 1 (by intro ψ hψ; simp [hψ]), trivial_coeff, ite_eq_left rfl]
    ring
  rw [expand, ← he, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ ψ : Spectrum S, ‖coefficient a ψ‖ * E := by
      apply sum_le_sum
      intro ψ _
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (h ψ) (norm_nonneg _)
    _ = E := by rw [← sum_mul, coefficient_mass, one_mul]

theorem scale_compare {n : ℕ} (hn : 1 ≤ n) (h : n ≤ 8 * N) (hx : 2 ≤ X) :
    scale n X ≤ 16 * scale N X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hxa : 0 < X := by linarith
  have ha : (2 : ℝ) ≤ 2 * N * X := by nlinarith
  have hb : (2 : ℝ) ≤ 2 * n * X := by nlinarith
  have hc : Real.log 2 ≤ Real.log (2 * N * X) := Real.log_le_log (by norm_num) ha
  have hd : Real.log (2 * n * X) ≤ 4 * Real.log (2 * N * X) := by
    calc
      _ ≤ Real.log (2 ^ 3 * (2 * N * X)) := by
        apply Real.log_le_log (by linarith)
        have he : (n : ℝ) ≤ 8 * N := by exact_mod_cast h
        nlinarith
      _ = 3 * Real.log 2 + Real.log (2 * N * X) := by
        rw [Real.log_mul (by norm_num) (by linarith), Real.log_pow]
        norm_num
      _ ≤ _ := by linarith
  unfold scale
  rw [show 16 * (Real.sqrt X * Real.log (2 * N * X) ^ 2) =
    Real.sqrt X * (4 * Real.log (2 * N * X)) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hd _) (Real.sqrt_nonneg _)

theorem oldClass (H : DirichletCharSumGRH C) (hs : OddSupport S) (a : Label S)
    (hN : (∏ p ∈ S, p) ≤ N) (hx : 2 ≤ X) :
    |logWeight X (matchesClass hs a) - X / (4 * 2 ^ S.card)| ≤
      16 * C * scale N X := by
  have hn : 1 ≤ modulus S := Nat.mul_pos (by decide : 0 < 8) (support_positive hs)
  have h := class_estimate (X := X) (E := 16 * C * scale N X) hs a (fun _ => 1) X (by
    intro ψ
    have h₀ := H.2 _ hn (liftChar hs ψ) X hx
    simp only [lift_is_principal] at h₀
    simp only [mul_one]
    exact h₀.trans (by
      rw [show 16 * C * scale N X = C * (16 * scale N X) by ring]
      exact mul_le_mul_of_nonneg_left
        (scale_compare hn (Nat.mul_le_mul_left _ hN) hx) H.1))
  rw [classSum_one] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  exact h

end TwistCompatibility.Elliptic.Analytic
