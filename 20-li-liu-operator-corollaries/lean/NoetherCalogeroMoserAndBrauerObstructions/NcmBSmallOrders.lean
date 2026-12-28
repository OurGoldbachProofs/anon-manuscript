import NoetherCalogeroMoserAndBrauerObstructions.NcmBSmallSubgroups
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

variable {G : Type} [Group G]

theorem bogomolov_cyclic [IsCyclic G] : Subsingleton (BogomolovMultiplier G) := by
  apply subsingleton_of_forall_eq 0
  intro a
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨f,hf⟩ := c.property.2 ⊤ (brauer_cyclic_bicyclic _)
  exact (bogomolov_zero_iff c).mpr ⟨f,fun g h => hf g (by simp) h (by simp)⟩

theorem bogomolov_sylow_bound [Finite G] (p n m : ℕ) [Fact p.Prime] (h : Nat.card G = n)
    (hs : p ^ n.factorization p = p ∨ p ^ n.factorization p = 4)
    (hm : p ^ n.factorization p * m = n)
    (a : BogomolovMultiplier G) : m • a = 0 := by
  let S : Sylow p G := Classical.arbitrary _
  let H := S.toSubgroup
  have hc : Nat.card H = p ^ n.factorization p := by
    rw [← h]
    exact S.card_eq_multiplicity
  have hb : IsBicyclicSubgroup H := by
    rcases hs with hs|hs
    · have := isCyclic_of_prime_card (hc.trans hs)
      exact brauer_cyclic_bicyclic H
    exact brauer_four_bicyclic H (hc.trans hs)
  have hi : H.index = m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
    rw [H.card_mul_index, hc, hm, h]
  rw [← hi]
  exact bogomolov_index_kills H hb a

theorem bogomolov_order_twelve [Finite G] (h : Nat.card G = 12) :
    Subsingleton (BogomolovMultiplier G) := by
  apply subsingleton_of_forall_eq 0
  intro a
  have h₂ := bogomolov_sylow_bound 2 12 3 h (by decide +kernel) (by decide +kernel) a
  have h₃ := bogomolov_sylow_bound 3 12 4 h (by decide +kernel) (by decide +kernel) a
  simpa using bogomolov_gcd_kills a h₂ h₃

theorem bogomolov_order_sixty [Finite G] (h : Nat.card G = 60) :
    Subsingleton (BogomolovMultiplier G) := by
  apply subsingleton_of_forall_eq 0
  intro a
  have h₂ := bogomolov_sylow_bound 2 60 15 h (by decide +kernel) (by decide +kernel) a
  have h₃ := bogomolov_sylow_bound 3 60 20 h (by decide +kernel) (by decide +kernel) a
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₅ := bogomolov_sylow_bound 5 60 12 h (by decide +kernel) (by decide +kernel) a
  simpa using bogomolov_gcd_kills a (bogomolov_gcd_kills a h₂ h₃) h₅

theorem bogomolov_alternating_small (X : Type) [Fintype X] [DecidableEq X]
    (h : Nat.card X ≤ 5) : Subsingleton (BogomolovMultiplier (alternatingGroup X)) := by
  by_cases hs : Nat.card X ≤ 3
  · have := alternatingGroup.isCyclic_of_card_le_three hs
    exact bogomolov_cyclic
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases show Nat.card X = 4 ∨ Nat.card X = 5 by omega with h4|h5
  · exact bogomolov_order_twelve (by rw [nat_card_alternatingGroup,h4]; decide)
  exact bogomolov_order_sixty (by rw [nat_card_alternatingGroup,h5]; decide)

end NoetherCalogeroMoserAndBrauerObstructions
