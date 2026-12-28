import CaccettaHaggkvistFlagAlgebraSystems.ChcLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

inductive Mark where
  | blank | arrow | back
  deriving DecidableEq

def rev : Mark → Mark
  | .blank => .blank
  | .arrow => .back
  | .back => .arrow

@[simp] theorem rev_rev (a : Mark) : rev (rev a) = a := by cases a <;> rfl

variable {V : Type} (A : V → V → Prop)

noncomputable def mark (x y : V) : Mark := by
  classical
  exact if A x y then .arrow else if A y x then .back else .blank

variable {A} {x y : V}

@[simp] theorem arrow_iff : mark A x y = .arrow ↔ A x y := by
  classical
  unfold mark
  split_ifs <;> simp_all

theorem back_iff (ho : Oriented A) : mark A x y = .back ↔ A y x := by
  classical
  unfold mark
  by_cases h : A x y
  · simp [h, ho h]
  · simp [h]

@[simp] theorem blank_iff : mark A x y = .blank ↔ ¬ A x y ∧ ¬ A y x := by
  classical
  unfold mark
  split_ifs <;> simp_all

theorem mark_rev (ho : Oriented A) (x y : V) : mark A y x = rev (mark A x y) := by
  cases h : mark A x y with
  | blank => exact blank_iff.mpr (blank_iff.mp h).symm
  | arrow => exact (back_iff ho).mpr (arrow_iff.mp h)
  | back => exact arrow_iff.mpr ((back_iff ho).mp h)

def cyclic (a b c : Mark) : Bool :=
  (a == .arrow && b == .back && c == .arrow) ||
  (a == .back && b == .arrow && c == .back)

def valid (a b c d e f : Mark) : Bool :=
  !(cyclic a b d || cyclic a c e || cyclic b c f || cyclic d e f)

theorem no_cyclic (ho : Oriented A) (ht : ¬ Triangle A) (x y z : V) :
    cyclic (mark A x y) (mark A x z) (mark A y z) = false := by
  apply Bool.eq_false_iff.mpr
  intro hcy
  simp only [cyclic, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, arrow_iff, back_iff ho] at hcy
  rcases hcy with (⟨⟨h₁,h₂⟩,h₃⟩ | ⟨⟨h₁,h₂⟩,h₃⟩)
  · exact ht ⟨x,y,z,h₁,h₃,h₂⟩
  · exact ht ⟨x,z,y,h₂,h₃,h₁⟩

theorem valid_draw (ho : Oriented A) (ht : ¬ Triangle A) (x y z w : V) :
    valid (mark A x y) (mark A x z) (mark A x w)
      (mark A y z) (mark A y w) (mark A z w) = true := by
  simp [valid, no_cyclic ho ht]

end Chc
