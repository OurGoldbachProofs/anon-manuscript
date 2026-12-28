import MalleConjectureAndStackyTamagawaSystems.MstPermWreath

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*} [Fintype α]

omit [Fintype α] in
theorem blockPerm_return_fst (f : β → Equiv.Perm α) (h : Equiv.Perm β) (y : β) (x : α) :
    ((blockPerm f h ^ Function.minimalPeriod h y) (y, x)).1 = y := by
  have he : Function.Semiconj Prod.fst (blockPerm f h) h := fun _ => rfl
  rw [Equiv.Perm.coe_pow]
  exact (he.iterate_right _ (y, x)).trans Function.iterate_minimalPeriod

/-- The action in a block on its first return under the top permutation. -/
noncomputable def blockReturn (f : β → Equiv.Perm α) (h : Equiv.Perm β) (y : β) :
    Equiv.Perm α := by
  refine Equiv.ofBijective (fun x => ((blockPerm f h ^ Function.minimalPeriod h y) (y, x)).2)
    (Finite.injective_iff_bijective.mp ?_)
  intro x x' he
  have hh : (y, x) = (y, x') := (blockPerm f h ^ Function.minimalPeriod h y).injective
    (Prod.ext ((blockPerm_return_fst f h y x).trans (blockPerm_return_fst f h y x').symm) he)
  exact congrArg Prod.snd hh

theorem blockReturn_intertwines (f : β → Equiv.Perm α) (h : Equiv.Perm β) (y : β) :
    Function.Semiconj (Prod.mk y) (blockReturn f h y) (⇑(blockPerm f h ^ Function.minimalPeriod h y)) :=
  fun x => Prod.ext (blockPerm_return_fst f h y x).symm rfl

end MalleConjectureAndStackyTamagawaSystems
