module

public import StructuralGraphsAndMatroidFlow.SpecExamples

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

/-- The trace and multiplicity tests alone allow exactly four degrees.
This says nothing about existence of a graph of degree 57. -/
theorem mooreEquations (d : ℕ) :
    (2 ≤ d ∧ ∃ m k : ℕ, m + k = d^2 ∧
      ((m : ℝ) - k) * Real.sqrt (4 * (d : ℝ) - 3) = (d : ℝ)^2 - 2 * d) ↔
     (d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57) := by
  constructor
  · rintro ⟨hd, m, k, -, he⟩
    apply mooreFilter d hd ((m : ℤ) - k)
    have hreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hw := congrArg (fun x : ℝ => x^2) he
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hw
    exact_mod_cast hw
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨by decide, 2, 2, by decide, by norm_num⟩
  · refine ⟨by decide, 5, 4, by decide, ?_⟩
    rw [show 4 * ((3 : ℕ) : ℝ) - 3 = (3 : ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · refine ⟨by decide, 28, 21, by decide, ?_⟩
    rw [show 4 * ((7 : ℕ) : ℝ) - 3 = (5 : ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · refine ⟨by decide, 1729, 1520, by decide, ?_⟩
    rw [show 4 * ((57 : ℕ) : ℝ) - 3 = (15 : ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num

/-- The pentagon case is exceptional. Its two multiplicities coincide
and the discriminant is not a square. -/
theorem pentagonDiscriminant : ¬∃ s : ℕ, Real.sqrt (4 * (2 : ℝ) - 3) = s := by
  rintro ⟨s, hs⟩
  have h : (s : ℝ)^2 = 5 := by rw [← hs, Real.sq_sqrt (by norm_num)]; norm_num
  have hh : s^2 = 5 := by exact_mod_cast h
  by_cases he : s ≤ 2 <;> nlinarith

theorem pentagonOrder : Fintype.card (Fin 5) = 5 ∧
    (cycleGraph 5).IsSRGWith 5 2 0 1 := by
  have h := pentagonMoore
  exact ⟨by decide, mooreStrong h.1 h.2.1 h.2.2⟩

theorem petersenOrder : Fintype.card (Fin 5 × Bool) = 10 ∧
    petersen.IsSRGWith 10 3 0 1 := by
  have h := petersenMoore
  have e : Fintype.card (Fin 5 × Bool) = 10 := by simp
  exact ⟨e, e ▸ mooreStrong h.1 h.2.1 h.2.2⟩

end Spectral
end StructuralGraphsAndMatroidFlow
