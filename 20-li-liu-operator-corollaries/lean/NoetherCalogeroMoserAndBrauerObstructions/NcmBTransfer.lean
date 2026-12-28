import NoetherCalogeroMoserAndBrauerObstructions.NcmBInduction
import Mathlib.GroupTheory.Index

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

variable {G X : Type} [Group G] [MulAction G X]

theorem phase_transfer [Fintype X] {c : G → G → BrauerPhase}
    {D : G → X → BrauerPhase} (h : HasPhaseDefect c D) (g k : G) :
    Fintype.card X • c g k = (∑ x, D g x) + (∑ x, D k x) - ∑ x, D (g*k) x := by
  have e := congrArg (fun f : X → BrauerPhase => ∑ x, f x) (funext (h g k))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ] at e
  rw [← e, ← Equiv.sum_comp (MulAction.toPerm k) (D g)]
  rfl

theorem bogomolov_index_kills [Finite G] (H : Subgroup G)
    (hH : IsBicyclicSubgroup H) (a : BogomolovMultiplier G) : H.index • a = 0 := by
  classical
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk_surjective a
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨D,hD⟩ := phase_induce c.property.1 H (c.property.2 H hH)
    (fun x : G ⧸ H => x.out) (by
      intro g x
      apply QuotientGroup.eq.mp
      rw [QuotientGroup.out_eq']
      change g • x = g • (↑x.out : G ⧸ H)
      rw [QuotientGroup.out_eq'])
  rw [← QuotientAddGroup.mk_nsmul, bogomolov_zero_iff, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card]
  exact ⟨fun g => ∑ x, D g x, phase_transfer hD⟩

theorem bogomolov_gcd_kills {A : Type} [AddCommGroup A] (a : A) {m n : ℕ}
    (hm : m • a = 0) (hn : n • a = 0) : Nat.gcd m n • a = 0 := by
  rw [← natCast_zsmul a, Nat.gcd_eq_gcd_ab, add_smul, mul_comm (m:ℤ),
    mul_comm (n:ℤ), mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
    hm, hn, smul_zero, smul_zero, zero_add]

end NoetherCalogeroMoserAndBrauerObstructions
