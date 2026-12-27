import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ClassGroupRedeiLifting

namespace UnitTest
open Finset

/-- Stability of a rounded cosine recurrence, with the error measured
in integer units of the fixed scale. Factor the recurrence into rotations. -/
theorem recurrence (e : ℕ → ℂ) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (inv : w*z = 1) (start : e 0 = 0) (first : ‖e 1‖ ≤ 2)
    (N : ℕ) (step : ∀ j, j+2 ≤ N →
      ‖e (j+2) - (z+w)*e (j+1) + e j‖ ≤ 7) :
    ∀ n, n ≤ N → ‖e n‖ ≤ 10*(n:ℝ)^2 := by
  have d (n : ℕ) (h : n+1 ≤ N) : ‖e (n+1) - z*e n‖ ≤ 2+7*(n:ℝ) := by
    induction n with
    | zero => simpa [start] using first
    | succ n ih =>
      have s := step n h
      have b := ih (by omega)
      have eq : e (n+2) - z*e (n+1) =
          (e (n+2) - (z+w)*e (n+1) + e n) + w*(e (n+1) - z*e n) := by
        rw [mul_sub,← mul_assoc w z,inv]
        ring
      rw [eq]
      apply (norm_add_le _ _).trans
      rw [norm_mul,hw,one_mul]
      push_cast
      linarith
  intro n
  induction n with
  | zero => simp [start]
  | succ n ih =>
    intro h
    have a := d n h
    have b := ih (by omega)
    have c := norm_add_le (e (n+1) - z*e n) (z*e n)
    rw [sub_add_cancel,norm_mul,hz,one_mul] at c
    push_cast
    linarith [show (0:ℝ) ≤ n by positivity]

theorem product_small {I : Type} (f : I → ℝ) (s : Finset I) (h : s.Nonempty)
    (small : ∀ i, |f i| < 1) : |∏ i ∈ s, f i| < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s ha ih =>
    rw [prod_insert ha,abs_mul]
    rcases s.eq_empty_or_nonempty with e|g
    · subst s; simpa using small a
    calc
      _ ≤ |f a| * 1 := mul_le_mul_of_nonneg_left (ih g).le (abs_nonneg _)
      _ < 1 := by simpa using small a

/-- Integrality of a norm turns coarse relative enclosures into equality. -/
theorem rigidity {K I : Type} [Field K] [Fintype I] [Nonempty I]
    (σ : I → K →+* ℝ) (a : K) (n : ℤ) (integer : ∏ i, (σ i a - 1) = (n:ℝ))
    (bounds : ∀ i, 0 < σ i a ∧ σ i a < 2) : a = 1 := by
  have u := product_small (fun i => σ i a - 1) univ univ_nonempty
    (fun i => abs_lt.mpr (by constructor <;> linarith [(bounds i).1,(bounds i).2]))
  rw [integer] at u
  have g : |n| < 1 := by exact_mod_cast u
  have zero : n = 0 := by rw [abs_lt] at g; omega
  rw [zero,Int.cast_zero] at integer
  obtain ⟨i,_,h⟩ := Finset.prod_eq_zero_iff.mp integer
  exact (σ i).injective ((sub_eq_zero.mp h).trans (map_one _).symm)

theorem fifth {K I : Type} [Field K] [Fintype I] [Nonempty I]
    (σ : I → K →+* ℝ) (v u : K) (hu : u ≠ 0) (n : ℤ)
    (integer : ∏ i, (σ i (v^5/u)-1) = (n:ℝ))
    (enclosures : ∀ i, 0 < σ i u ∧ σ i u < 2*(σ i v)^5 ∧ (σ i v)^5 < 2*σ i u) :
    v^5 = u := by
  apply (div_eq_one_iff_eq hu).mp
  apply rigidity σ _ n integer
  intro i
  obtain ⟨p,b,c⟩ := enclosures i
  rw [map_div₀,map_pow]
  exact ⟨div_pos (by linarith) p,(div_lt_iff₀ p).mpr c⟩

end UnitTest

end ClassGroupRedeiLifting
