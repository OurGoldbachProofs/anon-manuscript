import MalleConjectureAndStackyTamagawaSystems.MstPermWreath

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α β : Type*}

/-- The full imprimitive wreath product in the indicated faithful actions. -/
def blockGroup (A : Subgroup (Equiv.Perm α)) (H : Subgroup (Equiv.Perm β)) :
    Subgroup (Equiv.Perm (β × α)) where
  carrier := {u | ∃ f : β → Equiv.Perm α, ∃ h : Equiv.Perm β,
    (∀ y, f y ∈ A) ∧ h ∈ H ∧ blockPerm f h = u}
  one_mem' := ⟨1, 1, fun _ => A.one_mem, H.one_mem, blockPerm_one⟩
  mul_mem' := by
    rintro _ _ ⟨f, h, hf, hh, rfl⟩ ⟨g, k, hg, hk, rfl⟩
    exact ⟨_, _, fun y => A.mul_mem (hf (k y)) (hg y), H.mul_mem hh hk,
      (blockPerm_mul f g h k).symm⟩
  inv_mem' := by
    rintro _ ⟨f, h, hf, hh, rfl⟩
    exact ⟨_, _, fun y => A.inv_mem (hf (h⁻¹ y)), H.inv_mem hh, (blockPerm_inv f h).symm⟩

theorem blockPerm_mem {A : Subgroup (Equiv.Perm α)} {H : Subgroup (Equiv.Perm β)}
    {f : β → Equiv.Perm α} {h : Equiv.Perm β} (hf : ∀ y, f y ∈ A) (hh : h ∈ H) :
    blockPerm f h ∈ blockGroup A H := ⟨_, _, hf, hh, rfl⟩

noncomputable def blockGroupEquiv [Nonempty α]
    (A : Subgroup (Equiv.Perm α)) (H : Subgroup (Equiv.Perm β)) :
    (β → A) × H ≃ blockGroup A H := by
  refine Equiv.ofBijective (fun z => ⟨blockPerm (fun y => (z.1 y).val) z.2.val,
    blockPerm_mem (fun y => (z.1 y).property) z.2.property⟩) ⟨?_, ?_⟩
  · intro z w e
    have ee : blockPerm (fun y => (z.1 y).val) z.2.val =
        blockPerm (fun y => (w.1 y).val) w.2.val := congrArg Subtype.val e
    obtain ⟨he, hh⟩ := blockPerm_injective ee
    exact Prod.ext (funext fun y => Subtype.ext (congrFun he y)) (Subtype.ext hh)
  · rintro ⟨u, f, h, hf, hh, rfl⟩
    exact ⟨(fun y => ⟨f y, hf y⟩, ⟨h, hh⟩), rfl⟩

theorem blockGroup_card [Nonempty α] [Fintype α] [Fintype β]
    (A : Subgroup (Equiv.Perm α)) (H : Subgroup (Equiv.Perm β)) :
    Nat.card (blockGroup A H) = Nat.card A ^ Fintype.card β * Nat.card H := by
  classical
  rw [← Nat.card_congr (blockGroupEquiv A H), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end MalleConjectureAndStackyTamagawaSystems
