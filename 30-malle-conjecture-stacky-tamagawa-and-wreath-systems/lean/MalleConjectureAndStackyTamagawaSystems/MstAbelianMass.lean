import MalleConjectureAndStackyTamagawaSystems.MstStackMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {G : Type*} [CommGroup G]

theorem abelianFixed (x : G) (q : ℕ) :
    fixedClass q (ConjClasses.mk x) ↔ x ^ q = x := by
  rw [fixedClassAt,isConj_iff]
  constructor
  · rintro ⟨y,h⟩
    rw [mul_comm y, mul_assoc, mul_inv_cancel, mul_one] at h
    exact h.symm
  · intro h
    exact ⟨1, by simp [h]⟩

theorem abelianMass [Fintype G] (x : G) (q : ℕ) [DecidableEq G] :
    classMass q (ConjClasses.mk x) = if x ^ q = x then 1 else 0 := by
  split
  · exact massAtFixed _ _ ((abelianFixed _ _).2 ‹_›)
  · exact massAtMoving _ _ (mt (abelianFixed _ _).1 ‹_›)

theorem abelianSplit [Fintype G] (x : G) (q : ℕ) (h : x ^ q = 1) :
    classMass (q+1) (ConjClasses.mk x) = 1 := by
  apply massAtFixed
  rw [abelianFixed, pow_succ, h, one_mul]

end MalleConjectureAndStackyTamagawaSystems
