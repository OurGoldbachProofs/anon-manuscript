import NoetherCalogeroMoserAndBrauerObstructions.NcmBCentralExchange
import NoetherCalogeroMoserAndBrauerObstructions.NcmBSmallOrders

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open MulAction

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The induction step handles degrees six and seven as well. -/
theorem bogomolov_alternating_step (h : 6 ≤ Nat.card X)
    (ih : ∀ a : X, Subsingleton (BogomolovMultiplier (alternatingGroup {z : X // z ≠ a}))) :
    Subsingleton (BogomolovMultiplier (alternatingGroup X)) := by
  obtain ⟨u⟩ : Nonempty (Fin 3 ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      omega)
  let a := u 0
  let p := fun z : X => z ≠ a
  have := alternatingGroup.isPretransitive_of_three_le_card X (by omega)
  have := alternatingGroup.isMultiplyPretransitive X
  have : IsMultiplyPretransitive (alternatingGroup X) X 2 :=
    isMultiplyPretransitive_of_le (n := Nat.card X - 2) (by omega) (by omega)
  have : IsMultiplyPretransitive (alternatingGroup X) X 3 :=
    isMultiplyPretransitive_of_le (n := Nat.card X - 2) (by omega) (by omega)
  choose r hr using (fun x : X => exists_smul_eq (alternatingGroup X) a x)
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective z
  have hs := brauer_split_image c (brauerExtend p) (brauerExtend_injective p) (ih a)
  obtain ⟨D,hd⟩ := phase_induce c.property.1 _ hs r (by
    intro g x
    apply brauerExtend_range
    intro y hy
    have ey : y = a := not_not.mp hy
    rw [ey, mul_smul, inv_smul_eq_iff, mul_smul, hr, hr])
  exact (bogomolov_zero_iff c).mpr
    (phase_descend hd (brauer_point_difference hd h) (u 0) (u 1) (u 2)
      ⟨u.injective.ne (by decide),u.injective.ne (by decide),u.injective.ne (by decide)⟩)

/-- Vanishing for every finite alternating group by descent on point stabilizers.
No classification of Schur multipliers is required. -/
theorem bogomolov_alternating (X : Type) [Fintype X] [DecidableEq X] :
    Subsingleton (BogomolovMultiplier (alternatingGroup X)) := by
  generalize h : Nat.card X = n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    rcases le_or_gt n 5 with hs|hs
    · exact bogomolov_alternating_small _ (by omega)
    refine bogomolov_alternating_step (by omega) (fun a => ?_)
    apply ih _ _ _ rfl
    rw [← h, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := a) (not_not.mpr rfl)

theorem bogomolov_alternating_fin (n : ℕ) :
    Subsingleton (BogomolovMultiplier (alternatingGroup (Fin n))) :=
  bogomolov_alternating _

end NoetherCalogeroMoserAndBrauerObstructions
