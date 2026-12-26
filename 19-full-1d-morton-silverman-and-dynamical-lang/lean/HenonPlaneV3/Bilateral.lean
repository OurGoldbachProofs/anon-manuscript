import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace ShiftDynamics

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
variable {A B R : ℝ} {d : ℕ}

/-- B is one at finite places and two at archimedean places. -/
def SumBound (B : ℝ) : Prop := ∀ x y : K, v (x + y) ≤ B * max (v x) (v y)

theorem finiteBound (h : IsNonarchimedean v) : SumBound v 1 := by
  intro x y
  rw [one_mul]
  exact h _ _

theorem infiniteBound : SumBound v 2 := by
  intro x y
  exact (v.add_le _ _).trans (by
    linarith only [le_max_left (v x) (v y), le_max_right (v x) (v y)])

theorem leading {x e : K} (hb : SumBound v B) (h : B * v e < v x ^ d) :
    v x ^ d ≤ B * v (x ^ d + e) := by
  have hz := hb (x ^ d + e) (-e)
  rw [add_neg_cancel_right, v.map_neg, v.map_pow] at hz
  have hB : 0 ≤ B := by
    have h₁ := hb 1 0
    simp [v.map_one, v.map_zero] at h₁
    linarith only [h₁]
  rw [mul_max_of_nonneg _ _ hB] at hz
  exact (le_max_iff.mp hz).resolve_right (not_le.mpr h)

/-- The old-coordinate part of a row is absorbed in e. The triangular
part is a sum of products of coefficients and newly recovered coordinates. -/
theorem sumBoundList (hb : SumBound v B) (hB : 1 ≤ B) {M : ℝ} (hM : 0 ≤ M)
    (l : List K) (h : ∀ y ∈ l, v y ≤ M) : v l.sum ≤ B^l.length * M := by
  have h₀ := zero_le_one.trans hB
  induction l with
  | nil => simpa using hM
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, pow_succ', mul_assoc]
    refine (hb _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) h₀)
    · exact (h _ List.mem_cons_self).trans (le_mul_of_one_le_left hM (one_le_pow₀ hB))
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem reverseBlock (hb : SumBound v B) (hB : 1 ≤ B) (hA : 1 ≤ A)
    {m : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (x e : Fin m → K) (terms : Fin m → List (K × K))
    (hsize : ∀ i, (terms i).length ≤ m)
    (hterms : ∀ i, ∀ t ∈ terms i, v t.1 ≤ A ∧ v t.2 ≤ Y)
    (he : ∀ i, B * v (e i) < R ^ d)
    (hr : ∀ i, x i ^ d + e i = ((terms i).map fun t => t.1 * t.2).sum)
    (hmax : ∃ i, v (x i) = R) : R ^ d ≤ B^(m+1) * A * Y := by
  obtain ⟨i, hi⟩ := hmax
  have h := he i
  rw [← hi] at h ⊢
  have ha := zero_le_one.trans hA
  have hM := mul_nonneg ha hY
  refine (leading v hb h).trans ?_
  rw [hr i, pow_succ', mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hB)
  apply (sumBoundList v hb hB hM _ ?_).trans
  · rw [List.length_map]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (hsize i)) hM
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    rw [v.map_mul]
    exact mul_le_mul (hterms i t ht).1 (hterms i t ht).2 (v.nonneg _) ha

#print axioms finiteBound
#print axioms infiniteBound
#print axioms leading
#print axioms sumBoundList
#print axioms reverseBlock
end ShiftDynamics
