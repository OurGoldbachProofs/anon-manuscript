import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {α : Type*} [Fintype α]

/-- Fixed points each contribute one orbit. -/
noncomputable def permOrbitCount (g : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g))

/-- The permutation index in the given action. -/
noncomputable def permIndex (g : Equiv.Perm α) : ℕ :=
  Fintype.card α - permOrbitCount g

theorem permOrbitCount_le (g : Equiv.Perm α) : permOrbitCount g ≤ Fintype.card α := by
  simpa only [permOrbitCount, Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_surjective (Quotient.mk (Equiv.Perm.SameCycle.setoid g))
      Quotient.mk_surjective

theorem permIndex_add_orbits (g : Equiv.Perm α) :
    permIndex g + permOrbitCount g = Fintype.card α :=
  Nat.sub_add_cancel (permOrbitCount_le g)

theorem permIndex_lt_card [Nonempty α] (g : Equiv.Perm α) :
    permIndex g < Fintype.card α := by
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid g)) :=
    ⟨Quotient.mk _ (Classical.arbitrary α)⟩
  have h : 0 < permOrbitCount g := Nat.card_pos
  have := permIndex_add_orbits g
  omega

omit [Fintype α] in
theorem perm_point_periodic (g : Equiv.Perm α) (x : α) :
    Function.IsPeriodicPt g (orderOf g) x := by
  change (⇑g)^[orderOf g] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

theorem perm_period_pos (g : Equiv.Perm α) (x : α) :
    0 < Function.minimalPeriod g x :=
  (perm_point_periodic g x).minimalPeriod_pos (orderOf_pos g)

omit [Fintype α] in
theorem perm_period_dvd (g : Equiv.Perm α) (x : α) :
    Function.minimalPeriod g x ∣ orderOf g :=
  (perm_point_periodic g x).minimalPeriod_dvd

theorem perm_period_same (g : Equiv.Perm α) {x y : α} (h : g.SameCycle x y) :
    Function.minimalPeriod g y = Function.minimalPeriod g x := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow]
  exact Function.minimalPeriod_apply_iterate
    (Function.minimalPeriod_pos_iff_mem_periodicPts.mp (perm_period_pos g x)) n

/-- Orbit parametrization by the iterates before the first return. -/
noncomputable def permOrbitEquiv (g : Equiv.Perm α) (x : α) :
    Fin (Function.minimalPeriod g x) ≃
      {y : α // Quotient.mk (Equiv.Perm.SameCycle.setoid g) y = Quotient.mk _ x} := by
  refine Equiv.ofBijective (fun n => ⟨(⇑g)^[n.val] x, ?_⟩) ⟨?_, ?_⟩
  · rw [← Equiv.Perm.coe_pow]
    exact Quotient.sound ((Equiv.Perm.sameCycle_pow_left).mpr (Equiv.Perm.SameCycle.refl g x))
  · intro i j h
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := g) (x := x)
      i.isLt j.isLt (congrArg Subtype.val h))
  · rintro ⟨y, h⟩
    have hxy : g.SameCycle x y := Quotient.exact h.symm
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    refine ⟨⟨n % Function.minimalPeriod g x, Nat.mod_lt _ (perm_period_pos g x)⟩,
      Subtype.ext ?_⟩
    rw [Equiv.Perm.coe_pow] at hn
    exact Function.iterate_mod_minimalPeriod_eq.trans hn

end MalleConjectureAndStackyTamagawaSystems
