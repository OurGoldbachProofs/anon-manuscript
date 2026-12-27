import ListEdgeColoringPfaffianAndBurnsideSystems.LecRounds
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Rounds
variable {V : Type}

def mate (c : Rounds V) (t i : V) : V := (c.row i).symm t

theorem mate_iff (c : Rounds V) (t i j : V) : c.mate t i = j ↔ c.row i j = t :=
  (c.row i).symm_apply_eq.trans eq_comm

@[simp] theorem mate_twice (c : Rounds V) (t i : V) : c.mate t (c.mate t i) = i := by
  rw [mate_iff, flip]
  exact (c.row i).apply_symm_apply t

@[simp] theorem mate_self (c : Rounds V) (t i : V) : c.mate t i = i ↔ i = t := by
  rw [mate_iff, diag]

theorem mate_natural {e : Equiv.Perm V} {c : Rounds V} (h : rename e c = c)
    (t i : V) : c.mate (e t) (e i) = e (c.mate t i) := by
  rw [mate_iff, (fixed_iff _ _).mp h, (mate_iff _ _ _ _).mp rfl]

theorem moved_colour {e : Equiv.Perm V} {c : Rounds V} (h : rename e c = c)
    {x y : V} (hx : e x ≠ x) (hy : e y = y) : e (c.row x y) ≠ c.row x y := by
  rw [← (fixed_iff _ _).mp h, hy, flip, flip c x y]
  exact (c.row y).injective.ne hx

variable [Fintype V] [DecidableEq V]

theorem even_support {e : Equiv.Perm V} {c : Rounds V} (h : rename e c = c)
    {t : V} (ht : e t = t) : Even e.support.card := by
  have eq : ∑ _i ∈ e.support, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => c.mate t i) (fun _ _ => by decide) ?_ ?_
      (fun i _ => mate_twice c t i)
    · intro i hi _ hh
      have he := (mate_self c t i).mp hh
      exact (Equiv.Perm.mem_support.mp hi) (he ▸ ht)
    intro i hi
    apply Equiv.Perm.mem_support.mpr
    intro he
    have eq := mate_natural h t (c.mate t i)
    rw [ht, he, mate_twice] at eq
    exact (Equiv.Perm.mem_support.mp hi) eq.symm
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at eq
  exact ZMod.natCast_eq_zero_iff_even.mp eq

theorem few_fixed {e : Equiv.Perm V} {c : Rounds V} (h : rename e c = c)
    {x : V} (hx : e x ≠ x) : Fintype.card V < 2 * e.support.card := by
  let S := Finset.univ \ e.support
  have le : S.card ≤ (e.support.erase x).card := by
    refine Finset.card_le_card_of_injOn (c.row x) ?_ (c.row x).injective.injOn
    intro y hy
    have hfy := not_not.mp (mt Equiv.Perm.mem_support.mpr (Finset.mem_sdiff.mp hy).2)
    refine Finset.mem_erase.mpr ⟨?_, Equiv.Perm.mem_support.mpr (moved_colour h hx hfy)⟩
    intro ey
    exact hx (((c.row x).injective (ey.trans (c.diag x).symm)) ▸ hfy)
  have hx' := Equiv.Perm.mem_support.mpr hx
  have lt := le.trans_lt (Finset.card_erase_lt_of_mem hx')
  unfold S at lt
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at lt
  omega

end Rounds

end Lec
