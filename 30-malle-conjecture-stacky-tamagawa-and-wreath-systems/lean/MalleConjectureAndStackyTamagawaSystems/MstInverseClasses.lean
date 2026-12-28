import MalleConjectureAndStackyTamagawaSystems.MstStackMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [Group G]

theorem realClassOdd [Fintype G] (x t : G) (k : ℕ)
    (hx : x ^ (2*k) = 1) (ht : t * x * t⁻¹ = x⁻¹) (hk : 0 < k) :
    classMass (2*k-1) (ConjClasses.mk x) = 1 := by
  apply massAtFixed
  rw [fixedClassAt, isConj_iff]
  refine ⟨t,?_⟩
  rw [ht, inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (by omega), hx]

theorem involutionMass [Fintype G] (x : G) (k : ℕ) (hx : x * x = 1) :
    classMass (2*k+1) (ConjClasses.mk x) = 1 := by
  apply massAtFixed
  rw [fixedClassAt, pow_succ, pow_mul, sq, hx, one_pow, one_mul]

end MalleConjectureAndStackyTamagawaSystems
