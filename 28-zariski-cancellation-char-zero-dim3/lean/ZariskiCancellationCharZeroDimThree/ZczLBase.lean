import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Local nilpotence refers to an exponent depending on the input. -/
def IsLND (D : Derivation k A A) : Prop :=
  ∀ a : A, ∃ n : ℕ, (D^[n]) a = 0

/-- The constants of a derivation, as a subalgebra over the original base. -/
def lndKer (D : Derivation k A A) : Subalgebra k A where
  carrier := {x | D x = 0}
  mul_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x * y) = 0
    rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro x y hx hy
    change D x = 0 at hx
    change D y = 0 at hy
    change D (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  algebraMap_mem' := fun r => D.map_algebraMap r

theorem mem_lndKer (D : Derivation k A A) (x : A) : x ∈ lndKer D ↔ D x = 0 :=
  Iff.rfl

theorem zero_isLND : IsLND (0 : Derivation k A A) := fun _ => ⟨1, rfl⟩

theorem lndKer_eq_top_iff (D : Derivation k A A) :
    lndKer D = ⊤ ↔ D = 0 := by
  constructor
  · intro h
    apply Derivation.ext
    intro a
    change D a = 0
    rw [← mem_lndKer, h]
    exact Algebra.mem_top
  · rintro rfl
    apply top_unique
    intro a _
    exact (mem_lndKer _ a).mpr rfl

theorem lnd_iterate_zero (D : Derivation k A A) (n : ℕ) : (D^[n]) 0 = 0 :=
  Function.iterate_fixed (map_zero D) n

theorem lnd_kill_later {D : Derivation k A A} {n m : ℕ} {a : A}
    (ha : (D^[n]) a = 0) (h : n ≤ m) : (D^[m]) a = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply, ha, lnd_iterate_zero]

theorem lnd_iterate_add (D : Derivation k A A) (n : ℕ) (a b : A) :
    (D^[n]) (a + b) = (D^[n]) a + (D^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem lnd_iterate_mul_const (D : Derivation k A A) {a : A} (ha : D a = 0)
    (n : ℕ) (b : A) : (D^[n]) (a * b) = a * (D^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, D.leibniz, ha, smul_zero, add_zero, smul_eq_mul,
      Function.iterate_succ_apply']

end ZariskiCancellationCharZeroDimThree
