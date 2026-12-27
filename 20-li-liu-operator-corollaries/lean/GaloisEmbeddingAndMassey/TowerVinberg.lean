import GaloisEmbeddingAndMassey.TowerFiltration
import GaloisEmbeddingAndMassey.Interfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Tower
noncomputable section

open Module

/-- Evaluation of the degree less than n truncation of the Hilbert polynomial. -/
def series (h : ℕ → ℚ) (t : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (h (i+1) - h i) * t^i

def excess (h : ℕ → ℚ) (d r : ℕ) (n : ℕ) : ℚ :=
  h (n+1) - d * h n + r * h (n-1) - 1

/-- Boundary term for summation by parts at an arbitrary truncation. -/
def remainder (h : ℕ → ℚ) (d r : ℕ) (t : ℚ) (n : ℕ) : ℚ :=
  1 + t^n * ((1 - d : ℚ) * h n + r * h (n-1) - 1 + r * t * (h n - h (n-1)))

theorem abel_step (h : ℕ → ℚ) (d r : ℕ) (t : ℚ) (n : ℕ) :
    (1-d*t+r*t^2) * series h t (n+1) - remainder h d r t (n+1) =
    (1-d*t+r*t^2) * series h t n - remainder h d r t n +
      t^n * (1-t) * excess h d r n := by
  unfold series remainder excess
  rw [Finset.sum_range_succ, pow_succ, Nat.add_sub_cancel]
  ring

theorem truncation {h : ℕ → ℚ} {d r : ℕ} (hz : h 0 = 0) (he : ∀ n, 0 ≤ excess h d r n)
    {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    remainder h d r t n ≤ (1-d*t+r*t^2) * series h t n := by
  induction n with
  | zero => simp [series, remainder, hz]
  | succ n ih =>
    apply sub_nonneg.mp
    rw [abel_step]
    exact add_nonneg (sub_nonneg.mpr ih)
      (mul_nonneg (mul_nonneg (pow_nonneg ht n) (sub_nonneg.mpr hu)) (he n))

theorem polynomial_bound {h : ℕ → ℚ} {d r : ℕ} (hz : h 0 = 0)
    (he : ∀ n, 0 ≤ excess h d r n) {N : ℕ} (hs : ∀ n, N ≤ n → h n = h N)
    {t : ℚ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 ≤ (1-d*t+r*t^2) * series h t (N+1) := by
  apply le_trans _ (truncation hz he ht hu (N+1))
  have e := he (N+1)
  unfold excess at e
  rw [Nat.add_sub_cancel, hs (N+1) (by omega), hs (N+1+1) (by omega)] at e
  unfold remainder
  rw [Nat.add_sub_cancel, hs (N+1) (by omega)]
  apply le_add_of_nonneg_right
  exact mul_nonneg (pow_nonneg ht _) (by linarith)

theorem strict_rank {h : ℕ → ℚ} {d r : ℕ} (hd : 0 < d) (hz : h 0 = 0)
    (hm : Monotone h) (he : ∀ n, 0 ≤ excess h d r n)
    {N : ℕ} (hs : ∀ n, N ≤ n → h n = h N) :
    d^2 < 4*r := by
  by_cases h1 : d = 1
  · subst d
    have hr : r ≠ 0 := by
      intro hr
      have e := he N
      simp [excess, hr, hs (N+1) (by omega)] at e
      linarith
    omega
  let t : ℚ := 2 / d
  have hd' : (2 : ℚ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hd'' : (0 : ℚ) < d := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_iff₀ hd'').mpr (by linarith)
  have hl := polynomial_bound hz he hs ht hu
  have pos : 0 < 1-d*t+r*t^2 := by
    by_contra! h'
    have hp : 0 ≤ series h t (N+1) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i))) (pow_nonneg ht i)
    linarith [mul_nonpos_of_nonpos_of_nonneg h' hp]
  unfold t at pos
  field_simp at pos
  have res : (d : ℚ)^2 < 4*r := by linarith
  exact_mod_cast res

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {d r : ℕ} {π : FreeAlgebra K (Fin d) →ₐ[K] A}
variable {P : Fin r → Fin d → Fin d → FreeAlgebra K (Fin d)}

theorem filtration_mono (π : FreeAlgebra K (Fin d) →ₐ[K] A) :
    Antitone (filtration π) := antitone_nat_of_succ_le (filtration_step π)

theorem first_proper [Nontrivial A] {N : ℕ} (hn : filtration π N = ⊥) :
    filtration π 1 < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro h
  have eq (n : ℕ) : filtration π n = ⊤ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [filtration, ih]
      exact h
  exact top_ne_bot ((eq N).symm.trans hn)

variable [FiniteDimensional K A] [Nontrivial A]

omit [FiniteDimensional K A] [Nontrivial A] in
theorem hilbert_zero (π : FreeAlgebra K (Fin d) →ₐ[K] A) : hilbert π 0 = 0 := by
  unfold hilbert
  rw [filtration, finrank_top, sub_self]

theorem hilbert_pos {N : ℕ} (hn : filtration π N = ⊥) : 1 ≤ hilbert π 1 := by
  have h := Submodule.finrank_lt_finrank_of_lt (first_proper hn)
  rw [finrank_top] at h
  unfold hilbert
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast h

theorem hilbert_excess (h : Presentation π P) {N : ℕ} (hn : filtration π N = ⊥) :
    ∀ n, 0 ≤ excess (hilbert π) d r n := by
  intro n
  cases n with
  | zero => simpa [excess, hilbert_zero] using hilbert_pos hn
  | succ m =>
    unfold excess
    rw [Nat.succ_sub_one]
    linarith only [hilbert_pos hn, hilbert_step π P h m]

omit [FiniteDimensional K A] [Nontrivial A] in
theorem stable {N : ℕ} (hn : filtration π N = ⊥) (n : ℕ) (h : N ≤ n) :
    hilbert π n = hilbert π N := by
  have eq := filtration_mono π h
  rw [hn] at eq
  unfold hilbert
  rw [le_bot_iff.mp eq, hn]

/-- The finite-dimensional, nilpotent augmentation version with arbitrary higher terms. -/
theorem vinberg (h : Presentation π P) (hd : 0 < d) {N : ℕ} (hn : filtration π N = ⊥) :
    d^2 < 4*r := by
  apply strict_rank hd (hilbert_zero π) _ (hilbert_excess h hn) (stable hn)
  intro m n hmn
  exact sub_le_sub_left (Nat.cast_le.mpr (Submodule.finrank_mono (filtration_mono π hmn))) _

end
end GaloisEmbeddingAndMassey.Tower
