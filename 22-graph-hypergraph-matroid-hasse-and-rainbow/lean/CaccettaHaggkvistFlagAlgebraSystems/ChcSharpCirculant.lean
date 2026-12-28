import CaccettaHaggkvistFlagAlgebraSystems.ChcTransCycle
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Equiv.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! The d-th forward power of the directed n-cycle.
An arc adds a positive integer of size at most d modulo n. -/

namespace Sharp

variable {n d : ℕ}

def jump (x : Fin n) (t : ℕ) : Fin n :=
  ⟨(x.val + t) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

def circ (n d : ℕ) (x y : Fin n) : Prop :=
  ∃ t : ℕ, 0 < t ∧ t ≤ d ∧ x.val + t ≡ y.val [MOD n]

theorem jump_spec (x : Fin n) (t : ℕ) : x.val + t ≡ (jump x t).val [MOD n] :=
  (Nat.mod_modEq _ _).symm

theorem circ_iff {x y : Fin n} :
    circ n d x y ↔ ∃ i ∈ Finset.range d, jump x (i + 1) = y := by
  constructor
  · rintro ⟨t, ht, hl, hm⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    refine ⟨i, Finset.mem_range.mpr hl, Fin.ext ?_⟩
    exact ((jump_spec x (i + 1)).symm.trans hm).eq_of_lt_of_lt (Fin.isLt _) y.isLt
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, Nat.succ_pos _, Finset.mem_range.mp hi, jump_spec x _⟩

theorem circ_out (d : ℕ) (x : Fin n) :
    out (circ n d) x = (Finset.range d).image (fun i => jump x (i + 1)) := by
  ext y
  rw [mem_out, circ_iff, Finset.mem_image]

theorem circ_regular (hd : d < n) : Regular (circ n d) d := by
  intro x
  rw [circ_out, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hi' : i + 1 ≤ d := Finset.mem_range.mp hi
  have hj' : j + 1 ≤ d := Finset.mem_range.mp hj
  have he : x.val + (i + 1) ≡ x.val + (j + 1) [MOD n] := congrArg Fin.val h
  exact Nat.succ.inj ((he.add_left_cancel' _).eq_of_lt_of_lt
    (lt_of_le_of_lt hi' hd) (lt_of_le_of_lt hj' hd))

theorem circ_loopless (hd : d < n) : Loopless (circ n d) := by
  rintro x ⟨t, hp, ht, he⟩
  have hm : t ≡ 0 [MOD n] := Nat.ModEq.add_left_cancel' x.val he
  exact hp.ne' (hm.eq_of_lt_of_lt (lt_of_le_of_lt ht hd) (Nat.zero_lt_of_lt hd))

theorem rotate_iff (u x y : Fin n) :
    circ n d (u + x) (u + y) ↔ circ n d x y := by
  have h (z : Fin n) : (u + z).val ≡ u.val + z.val [MOD n] := by
    rw [Fin.val_add]
    exact Nat.mod_modEq _ _
  constructor
  · rintro ⟨t, ht, hd, he⟩
    refine ⟨t, ht, hd, Nat.ModEq.add_left_cancel' u.val ?_⟩
    rw [← Nat.add_assoc]
    exact ((h x).symm.add_right _).trans (he.trans (h y))
  · rintro ⟨t, ht, hd, he⟩
    refine ⟨t, ht, hd, ((h x).add_right _).trans ?_⟩
    rw [Nat.add_assoc]
    exact (he.add_left _).trans (h y).symm

theorem circ_transitive (n d : ℕ) : VertexTransitive (circ n d) := by
  intro x y
  let : NeZero n := ⟨(Nat.zero_lt_of_lt x.isLt).ne'⟩
  exact ⟨Equiv.addLeft (y - x), sub_add_cancel y x, rotate_iff _⟩

end Sharp

end Chc
