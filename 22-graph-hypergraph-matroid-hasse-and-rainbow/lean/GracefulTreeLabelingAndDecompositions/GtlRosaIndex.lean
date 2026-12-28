import GracefulTreeLabelingAndDecompositions.GtlCyclicShift
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

theorem split_interval {k m d : ℕ} (p : 0 < d) (q : d ≤ k*m) :
    ∃ i : Fin k, ∃ a, 1 ≤ a ∧ a ≤ m ∧ d = i.val*m+a := by
  have b : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at q; omega)
  have c : (d-1)/m < k := (Nat.div_lt_iff_lt_mul b).mpr (by omega)
  have t := Nat.div_add_mod (d-1) m
  have s := Nat.mod_lt (d-1) b
  rw [Nat.mul_comm] at t
  exact ⟨⟨_,c⟩,(d-1)%m+1,by omega,by omega,by dsimp; omega⟩

theorem separate_intervals {i j m a b : ℕ} (p : 1 ≤ a) (q : a ≤ m)
    (r : 1 ≤ b) (s : b ≤ m) (e : i*m+a = j*m+b) : i = j ∧ a = b := by
  have t : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have c := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul] at c
      omega
    · exact h
    · have c := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul] at c
      omega
  subst j
  exact ⟨rfl,by omega⟩

theorem offset_bound {k m : ℕ} (i : Fin k) : i.val*m+m ≤ k*m := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right m i.isLt

end GracefulTreeLabelingAndDecompositions
