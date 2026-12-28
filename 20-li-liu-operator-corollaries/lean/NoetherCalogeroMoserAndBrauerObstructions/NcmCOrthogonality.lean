import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

open scoped Classical

variable {n : ℕ} {E : Type*} [Field E] {z : E}

/-- A projector calculation in arbitrary characteristic prime to n. -/
theorem powerSum (w : E) (hw : w ^ n = 1) :
    ∑ i ∈ Finset.range n, w ^ i = if w = 1 then (n : E) else 0 := by
  split
  · next h => simp [h]
  · next h => rw [geom_sum_eq h, hw, sub_self, zero_div]

theorem orthogonal (hz : IsPrimitiveRoot z n) (l i : Fin n) :
    ∑ j : Fin n, (z ^ l.val / z ^ i.val) ^ j.val = if l = i then (n : E) else 0 := by
  have hn := hz.ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le l.val) l.isLt))
  have hw : (z ^ l.val / z ^ i.val) ^ n = 1 := by
    rw [div_pow, pow_right_comm z l.val n, pow_right_comm z i.val n, hz.pow_eq_one]
    simp
  have he : z ^ l.val / z ^ i.val = 1 ↔ l = i := by
    rw [div_eq_one_iff_eq (pow_ne_zero _ hn)]
    exact ⟨fun h => Fin.ext (hz.pow_inj l.isLt i.isLt h), by rintro rfl; rfl⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => (z ^ l.val / z ^ i.val) ^ j) n, powerSum _ hw, he]
  split <;> simp_all

theorem periodStep [NeZero n] (hz : IsPrimitiveRoot z n) (i : Fin n) :
    z ^ (i + 1).val = z ^ i.val * z := by
  have h (m : ℕ) : z ^ (m % n) = z ^ m := by rw [hz.eq_orderOf, pow_mod_orderOf]
  rw [Fin.val_add, h, pow_add, Fin.val_one', h, pow_one]

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
