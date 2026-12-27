import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.TailTransfer

/-- A bound after selecting an arbitrary residue independently at each modulus. -/
theorem residue_budget {ι κ : Type} (q : Finset ι) (k : Finset κ)
    (raw model lost : ι → ℝ) (term : ι → κ → ℝ) (B : ℝ)
    (hm : ∀ i ∈ q, |raw i - model i - ∑ j ∈ k, term i j| ≤ lost i)
    (he : ∀ i ∈ q, ∀ j ∈ k, |term i j| ≤ B) :
    ∑ i ∈ q, |raw i - model i| ≤
      (q.card : ℝ) * k.card * B + ∑ i ∈ q, lost i := by
  have h (i : ι) (hi : i ∈ q) : |raw i - model i| ≤ (k.card : ℝ) * B + lost i := by
    have hu : |∑ j ∈ k, term i j| ≤ (k.card : ℝ) * B := by
      calc
        _ ≤ ∑ j ∈ k, |term i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ k, B := Finset.sum_le_sum (he i hi)
        _ = _ := by simp
    have ht := abs_add_le (∑ j ∈ k, term i j)
      (raw i - model i - ∑ j ∈ k, term i j)
    rw [add_sub_cancel] at ht
    exact ht.trans (add_le_add hu (hm i hi))
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib]
  simp [mul_assoc]

/-- A finite weighted large-sieve block, with no constraint on the selected phases. -/
theorem block {ι : Type} (s : Finset ι) (w v : ι → ℝ) (E C : ℝ)
    (hw : ∑ i ∈ s, w i ^ 2 ≤ C)
    (hv : ∑ i ∈ s, v i ^ 2 ≤ E) :
    (∑ i ∈ s, w i * v i) ^ 2 ≤ C * E := by
  have h₁ : 0 ≤ ∑ i ∈ s, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ C := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw
  exact (Finset.sum_mul_sq_le_sq_mul_sq s w v).trans (mul_le_mul hw hv h₁ h₂)

/-- A single point can be counted at every modulus, even with reduced classes. -/
theorem same_point (s : Finset ℕ) (p : ℕ) (h : ∀ q ∈ s, 0 < q ∧ q.Coprime p) :
    ∃ a : ℕ → ℕ, (∀ q ∈ s, a q < q ∧ (a q).Coprime q) ∧
      (s.filter fun q => p ≡ a q [MOD q]).card = s.card := by
  refine ⟨fun q => p % q, ?_, ?_⟩
  · intro q hq
    refine ⟨Nat.mod_lt p (h q hq).1, ?_⟩
    change Nat.gcd (p % q) q = 1
    rw [← Nat.gcd_rec]
    exact (h q hq).2
  · simp [Nat.ModEq]

/-- The two error exponents force opposite strict inequalities in rank one. -/
theorem critical_window (q t : ℚ) (h : 0 ≤ q)
    (he : q + t + 1/2 < 1) : 1 < (1 - t) * 2 := by linarith

/-- Balancing the complete splitting sum and the small subgroup estimate. -/
theorem balance (r : ℚ) (hr : 2 ≤ r) :
    ∃ u σ : ℚ, 0 < σ ∧ u + 1/2 = 1 - σ ∧ (1-u)*(1+1/r) = 1 - σ ∧
      1/(r+1) < u ∧ u < 1/2 := by
  have a : 0 < r := by linarith
  have b : 0 < 2*r + 1 := by linarith
  refine ⟨(r+2)/(2*(2*r+1)), (r-1)/(2*(2*r+1)), ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) (by positivity)
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    nlinarith
  · field_simp
    linarith

/-- The additive major-arc width and the square-root conductor trade-off. -/
theorem dirichlet_box (d : ℚ) (hd : 0 ≤ d) (ht : d ≤ 2/3) :
    (1+d)/2 ≤ 5/6 ∧ (1+d)/2 + 1/3 - d ≤ 5/6 := by
  constructor <;> linarith

/-- The finite obstruction to detecting a sparse sample by cardinality alone. -/
theorem sparse_model (n t b : ℕ) (ht : t ≤ b) (hb : b ≤ n) :
    ∃ a e : Finset ℕ, a ⊆ e ∧ e ⊆ Finset.range n ∧ a.card = t ∧ e.card = b := by
  exact ⟨Finset.range t, Finset.range b, Finset.range_mono ht, Finset.range_mono hb,
    Finset.card_range _, Finset.card_range _⟩

end ArtinPrimeDistribution.TailTransfer
