import SerreUniformitySiegelAndNonSplitCartan.SusCDegree
import SerreUniformitySiegelAndNonSplitCartan.SusCExceptional

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Cartan

open Matrix
variable {k : Type*} [Field k]

theorem scalar_order : Nat.card (Subgroup.center (GL (Fin 2) k)) = Nat.card k - 1 := by
  have hi : Function.Injective (GeneralLinearGroup.scalar (Fin 2) (R := k)) := by
    intro a b h
    apply Units.ext
    simpa [GeneralLinearGroup.coe_scalar] using
      congrArg (fun g : GL (Fin 2) k => g.val 0 0) h
  rw [GeneralLinearGroup.center_eq_range_scalar,
    ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv,Nat.card_units]

theorem projective_order [Finite k] :
    Nat.card (GL (Fin 2) k ⧸ Subgroup.center (GL (Fin 2) k)) =
      Nat.card k * (Nat.card k ^ 2 - 1) := by
  have h := (Subgroup.center (GL (Fin 2) k)).index_mul_card
  rw [scalar_order, linear_order] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Finite.one_lt_card (α := k)))
  rw [← Subgroup.index,h]
  ring

theorem full_preimage_index [Finite k]
    (H : Subgroup (GL (Fin 2) k ⧸ Subgroup.center (GL (Fin 2) k))) :
    (H.comap (QuotientGroup.mk' _)).index * Nat.card H =
      Nat.card k * (Nat.card k ^ 2 - 1) := by
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
    H.index_mul_card, projective_order]

theorem exceptional_cut {G P : Type*} [Group G] [Group P] (f : G →* P)
    (h : Nonempty (f.range ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (f.range ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (f.range ≃* alternatingGroup (Fin 5))) :
    f.ker.index ≤ 60 ∧ ∀ x : G, orderOf (f x) ≤ 5 := by
  rw [Subgroup.index_ker]
  rcases h with e|e|e <;> obtain ⟨e⟩ := e
  · rw [Nat.card_congr e.toEquiv,projective_orders.1]
    refine ⟨by decide, fun x => ?_⟩
    have hh := symmetric_four_bound (e (f.rangeRestrict x)).val
    rw [Subgroup.orderOf_coe,e.orderOf_eq,← Subgroup.orderOf_coe] at hh
    exact hh
  · rw [Nat.card_congr e.toEquiv,projective_orders.2.1]
    refine ⟨by decide, fun x => ?_⟩
    have hh := symmetric_four_bound (e (f.rangeRestrict x))
    rw [e.orderOf_eq,← Subgroup.orderOf_coe] at hh
    exact hh
  · rw [Nat.card_congr e.toEquiv,projective_orders.2.2]
    refine ⟨by decide, fun x => ?_⟩
    have hh := alternating_five_bound (e (f.rangeRestrict x))
    rw [e.orderOf_eq,← Subgroup.orderOf_coe] at hh
    exact hh

end SerreUniformitySiegelAndNonSplitCartan.Cartan
