import Mathlib
import ArtinPrimeDistribution.ResidueMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ArtinPrimeDistribution.Convolutions

/-- A zero-weight representation contributes nothing, including at entangled moduli. -/
theorem local_sum {G : Type} [AddGroup G] [Fintype G] (w : G → ℚ)
    (hw : ∀ x, 0 ≤ w x) (n : G) :
    0 < ∑ x : G, w x * w (n-x) ↔
      ∃ x y, 0 < w x ∧ 0 < w y ∧ y+x = n := by
  rw [ResidueMass.support _ _ (fun i _ => mul_nonneg (hw i) (hw _))]
  constructor
  · rintro ⟨x, _, h⟩
    exact ⟨x, n-x, pos_of_mul_pos_left h (hw _), pos_of_mul_pos_right h (hw _),
      sub_add_cancel _ _⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, Finset.mem_univ _, by simpa using mul_pos hx hy⟩

/-- Two pieces of the circle have disjoint square budgets. -/
theorem exceptional_count {ι : Type} (s : Finset ι) (R : ι → ℝ)
    (M E : ℝ) (hm : ∀ i ∈ s, M ≤ |R i|) (hp : 0 ≤ M)
    (he : ∑ i ∈ s, R i ^ 2 ≤ E) :
    (s.card : ℝ) * M^2 ≤ E := by
  calc
    _ = ∑ _i ∈ s, M^2 := by simp
    _ ≤ ∑ i ∈ s, R i ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [sq_abs] using pow_le_pow_left₀ hp (hm i hi) 2
    _ ≤ _ := he

/-- A sparse set of discarded summands affects few binary sums in total. -/
theorem pairs {G : Type} [AddGroup G] [Fintype G] (bad all : G → ℚ) :
    ∑ n : G, ∑ x : G, bad x * all (n-x) =
      (∑ x : G, bad x) * ∑ y : G, all y := by
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight x) all

/-- Local expectation over a cylinder already specifying e valuation steps. -/
theorem cylinder {p : ℚ} (hp : 1 < p) (e : ℕ) :
    (1 - 1/p) * (1 + (e : ℚ) + 1/(p-1)) =
      1 + (e : ℚ)*(1-1/p) := by
  have h : p-1 ≠ 0 := by linarith
  have h' : p ≠ 0 := by linarith
  field_simp
  ring

theorem divisor_average {p : ℚ} (hp : 1 < p) :
    (1 - 1/p) * (1 + p/(p-1)^2) = 1 + 1/(p*(p-1)) := by
  have h : p-1 ≠ 0 := by linarith
  have h' : p ≠ 0 := by linarith
  field_simp
  ring

end ArtinPrimeDistribution.Convolutions
