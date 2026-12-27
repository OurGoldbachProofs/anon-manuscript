import SerreUniformitySiegelAndNonSplitCartan.SusSQuarticGlue
import SerreUniformitySiegelAndNonSplitCartan.SusSConic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {p : ℕ} [Fact p.Prime]

theorem goodParameterCount (p : ℕ) [Fact p.Prime] :
    p - 2 ≤ Nat.card {t : ZMod p // 1 + t ^ 2 ≠ 0} := by
  classical
  have hbad : Fintype.card {t : ZMod p // 1 + t ^ 2 = 0} ≤ 2 := by
    by_cases hex : ∃ t : ZMod p, 1 + t ^ 2 = 0
    · obtain ⟨x, hx⟩ := hex
      let f := fun t : {t : ZMod p // 1 + t ^ 2 = 0} => decide (t.1 = x)
      have hcov : ∀ t : {t : ZMod p // 1 + t ^ 2 = 0}, t.1 = x ∨ t.1 = -x := by
        intro t
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel (t.2.trans hx.symm))
      have hinj : Function.Injective f := by
        intro a b h
        simp only [f, decide_eq_decide] at h
        exact Subtype.ext (by have := hcov a; have := hcov b; grind)
      simpa using Fintype.card_le_of_injective f hinj
    · have : IsEmpty {t : ZMod p // 1 + t ^ 2 = 0} := ⟨fun t => hex ⟨t.1, t.2⟩⟩
      simp
  rw [Nat.card_eq_fintype_card]
  change p - 2 ≤ Fintype.card {t : ZMod p // ¬ 1 + t ^ 2 = 0}
  rw [Fintype.card_subtype_compl, ZMod.card]
  omega

/-- Distinct stable Lagrangians in the fourth power, before any isomorphism quotient. -/
theorem quarticGrowth {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Nontrivial V]
    (hp : 3 ≤ p) :
    ∃ f : {t : ZMod p // 1 + t ^ 2 ≠ 0} →
      Submodule (ZMod p) ((V × V) × (V × V)), Function.Injective f ∧
      (∀ t, ∃ a b : ZMod p, a ^ 2 + b ^ 2 = -1 ∧ f t = (mix a b).graph) ∧
      p - 2 ≤ Nat.card (Set.range f) := by
  obtain ⟨a, b, h⟩ := ZMod.sq_add_sq p (-1)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hv : (2 : ZMod p).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    rw [hz, ZMod.val_zero] at hv
    contradiction
  let f := fun t : {t : ZMod p // 1 + t ^ 2 ≠ 0} =>
    (mix (V := V) (rotatePoint a b t.1).1 (rotatePoint a b t.1).2).graph
  have hi : Function.Injective f := by
    intro t u he
    exact Subtype.ext (rotateUnique h h2 t.2 u.2 (mixGraphUnique he))
  refine ⟨f, hi, fun t => ⟨_, _, rotateNorm h t.2, rfl⟩, ?_⟩
  rw [← Nat.card_congr (Equiv.ofInjective f hi)]
  exact goodParameterCount p

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
