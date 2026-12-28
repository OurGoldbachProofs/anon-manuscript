import MalleConjectureAndStackyTamagawaSystems.MstPermEquivariance

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*}

/-- Block coordinates come first. The permutation of the second coordinate
depends on the block before transport. -/
def blockPerm (f : β → Equiv.Perm α) (h : Equiv.Perm β) : Equiv.Perm (β × α) where
  toFun p := (h p.1, f p.1 p.2)
  invFun p := (h.symm p.1, (f (h.symm p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem blockPerm_apply (f : β → Equiv.Perm α) (h : Equiv.Perm β) (y : β) (x : α) :
    blockPerm f h (y, x) = (h y, f y x) := rfl

theorem blockPerm_mul (f f' : β → Equiv.Perm α) (h h' : Equiv.Perm β) :
    blockPerm f h * blockPerm f' h' = blockPerm (fun y => f (h' y) * f' y) (h * h') :=
  Equiv.Perm.ext fun _ => rfl

theorem blockPerm_inv (f : β → Equiv.Perm α) (h : Equiv.Perm β) :
    (blockPerm f h)⁻¹ = blockPerm (fun y => (f (h⁻¹ y))⁻¹) h⁻¹ :=
  Equiv.Perm.ext fun _ => rfl

theorem blockPerm_one : blockPerm (1 : β → Equiv.Perm α) (1 : Equiv.Perm β) = 1 := rfl

theorem blockPerm_injective [Nonempty α] {f f' : β → Equiv.Perm α} {h h' : Equiv.Perm β}
    (e : blockPerm f h = blockPerm f' h') : f = f' ∧ h = h' := by
  constructor
  · funext y
    refine Equiv.Perm.ext fun x => ?_
    exact congrArg (fun t : Equiv.Perm (β × α) => (t (y, x)).2) e
  · refine Equiv.Perm.ext fun y => ?_
    exact congrArg (fun t : Equiv.Perm (β × α) => (t (y, Classical.arbitrary α)).1) e

theorem blockPerm_eq_one_iff [Nonempty α] (f : β → Equiv.Perm α) (h : Equiv.Perm β) :
    blockPerm f h = 1 ↔ f = 1 ∧ h = 1 := by
  refine ⟨fun e => blockPerm_injective (e.trans blockPerm_one.symm), ?_⟩
  rintro ⟨rfl, rfl⟩
  exact blockPerm_one

end MalleConjectureAndStackyTamagawaSystems
