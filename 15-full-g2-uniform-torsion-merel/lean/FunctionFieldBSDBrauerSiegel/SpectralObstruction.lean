module

public import FunctionFieldBSDBrauerSiegel.TowerOrbits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

noncomputable section
namespace FunctionFieldBSDBrauerSiegel

open scoped ComplexConjugate

def nearPhase (Q : ℝ) : ℂ :=
  ⟨1-1/(2*Q), Real.sqrt (1-(1-1/(2*Q))^2)⟩

theorem nearUnit {Q : ℝ} (h : 1 ≤ Q) : ‖nearPhase Q‖ = 1 := by
  have hp : 0 < Q := by linarith
  have hi : 1/(2*Q) ≤ 1 := by field_simp; linarith
  have hn : 0 ≤ 1-(1-1/(2*Q))^2 := by
    nlinarith [show 0 < 1/(2*Q) by positivity]
  have e : ‖nearPhase Q‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (1-1/(2*Q))*(1-1/(2*Q)) + Real.sqrt _ * Real.sqrt _ = 1
    rw [Real.mul_self_sqrt hn]
    ring
  nlinarith [norm_nonneg (nearPhase Q)]

theorem blockFactorization {Q : ℝ} (h : 1 ≤ Q) (w : ℂ) :
    (1-nearPhase Q*w)*(1-conj (nearPhase Q)*w) =
      1-(2-(Q : ℂ)⁻¹)*w+w^2 := by
  have hp : 0 < Q := by linarith
  have e : nearPhase Q + conj (nearPhase Q) = 2-(Q : ℂ)⁻¹ := by
    rw [Complex.add_conj]
    change (↑(2 * (1-1/(2*Q))) : ℂ) = _
    push_cast
    have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  have he : nearPhase Q * conj (nearPhase Q) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, nearUnit h]
    norm_num
  linear_combination w^2 * he - w * e

theorem blockValue {q : ℝ} (hq : 1 < q) (n : ℕ) :
    1-(2*q^n-1)*(q⁻¹)^n + q^(2*n)*(q⁻¹)^(2*n) = (q^n)⁻¹ := by
  rw [inv_pow, inv_pow, mul_inv_cancel₀ (by positivity : q^(2*n) ≠ 0)]
  field_simp
  ring

theorem obstructionSlope {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 0 < n) :
    Real.log ((q^n)⁻¹) / (2*n) = -Real.log q / 2 ∧ -Real.log q / 2 < 0 := by
  rw [Real.log_inv, Real.log_pow]
  constructor
  · field_simp
  · linarith [Real.log_pos hq]

theorem sparseMoments {n k : ℕ} (v : ℝ)
    (zero : k < n → v = 0) (size : |v| ≤ 2*n) :
    |v| ≤ 2 * (2 : ℝ)^k := by
  by_cases h : k < n
  · rw [zero h, abs_zero]
    positivity
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast le_of_not_gt h
  have hh : (k : ℝ) ≤ 2^k := by
    have e : (1 : ℝ) + k*1 ≤ (1+1 : ℝ)^k := by
      simpa [add_comm] using one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) k
    norm_num at e
    linarith
  linarith

theorem griffonTransfer {d : ℕ → ℕ} {S : ∀ i, Spectrum (d i)}
    (A : ∀ i, BSDData (S i)) (hH : ∀ i, 1 < (A i).H)
    (aux : Filter.Tendsto
      (fun i => Real.log (arithmeticScale (A i) / (A i).tau / (A i).H) / Real.log (A i).H)
      Filter.atTop (nhds 0))
    (star : Filter.Tendsto (fun i => Real.log (special (S i)) / Real.log (A i).H)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun i => Real.log ((A i).sha * (A i).R) / Real.log (A i).H)
      Filter.atTop (nhds 1) := by
  have e (i : ℕ) :
      Real.log ((A i).sha * (A i).R) / Real.log (A i).H =
      1 + Real.log (arithmeticScale (A i) / (A i).tau / (A i).H) / Real.log (A i).H +
      Real.log (special (S i)) / Real.log (A i).H := by
    have hp := scalePositive (A i)
    have ht := (A i).htau
    have hl := Real.log_pos (hH i)
    have h := brauerSiegel (A i) (hH i) le_rfl le_rfl
    rw [le_antisymm h.2 h.1, Real.log_div (by positivity) (A i).hH.ne']
    field_simp
    ring
  simp_rw [e]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add aux).add star

#print axioms nearUnit
#print axioms blockFactorization
#print axioms blockValue
#print axioms obstructionSlope
#print axioms sparseMoments
#print axioms griffonTransfer

end FunctionFieldBSDBrauerSiegel
