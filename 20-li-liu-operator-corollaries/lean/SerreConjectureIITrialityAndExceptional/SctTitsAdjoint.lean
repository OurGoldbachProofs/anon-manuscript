import SerreConjectureIITrialityAndExceptional.SctAdjointBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000

namespace SerreConjectureIITrialityAndExceptional.Tits

variable {K : Type} [Field K]
variable {A : Type} [Ring A] [Algebra K A]
variable (C : Cubic K A)


theorem adjoint (t : K) (ht : t ≠ 0) (X : J A) :
    sharp C t (sharp C t X) = norm C t X • X := by
  obtain ⟨a,b,c⟩ := X
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [sharp, norm, inv_mul_cancel₀ ht] using
      block C 1 1 t⁻¹ t (by simp) (inv_mul_cancel₀ ht) a b c
  · have h := block C t⁻¹ t 1 t⁻¹ (inv_mul_cancel₀ ht) (one_mul _) b c a
    rw [C.central (b*c), ← mul_assoc a b c, one_mul, add_comm _ (C.N a),
      ← add_assoc, one_smul] at h
    exact h
  · have h := block C t t⁻¹ t 1 (mul_inv_cancel₀ ht) (mul_one _) c a b
    rw [mul_assoc c, C.central c, one_mul, add_comm _ (C.N a), add_right_comm, one_smul] at h
    exact h

theorem rank_one_of_null (t : K) (ht : t ≠ 0) (X : J A)
    (hx : X ≠ 0) (hn : norm C t X = 0) : ∃ Y : J A, Y ≠ 0 ∧ sharp C t Y = 0 := by
  by_cases h : sharp C t X = 0
  · exact ⟨X,hx,h⟩
  exact ⟨_,h,by rw [adjoint C t ht, hn, zero_smul]⟩

end SerreConjectureIITrialityAndExceptional.Tits
