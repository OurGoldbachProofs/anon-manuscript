import GracefulTreeLabelingAndDecompositions.GtlLabels
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

variable {m n : ℕ}

theorem row_injective {i j a b : ℕ} (p : a < n) (q : b < n)
    (e : i*n+a = j*n+b) : i = j ∧ a = b := by
  have eq : i = j := by
    rcases lt_trichotomy i j with l|l|l
    · have t := Nat.mul_le_mul_right n l
      rw [Nat.succ_mul] at t
      omega
    · exact l
    · have t := Nat.mul_le_mul_right n l
      rw [Nat.succ_mul] at t
      omega
  subst j
  exact ⟨rfl,by omega⟩

theorem mirror_difference {q r : ℕ} (p : q ≤ m) (a : 0 < r) (b : r < n) :
    ∃ i l, i ≤ m ∧ 1 ≤ l ∧ l < n ∧
    ∀ x y, x+l = y → gap (i*n+x) ((m-i)*n+y) = q*n+r := by
  by_cases h : (m-q)%2 = 0
  · let i := (m-q)/2
    have t : m-i = i+q := by unfold i; omega
    refine ⟨i,r,by unfold i; omega,a,b,?_⟩
    intro x y e
    rw [t,Nat.add_mul]
    unfold gap
    omega
  · let i := (m+q+1)/2
    have t : i = (m-i)+(q+1) := by unfold i; omega
    have s : i*n = (m-i)*n+q*n+n := by
      calc
        _ = ((m-i)+(q+1))*n := congrArg (· * n) t
        _ = _ := by ring
    refine ⟨i,n-r,by unfold i; omega,by omega,by omega,?_⟩
    intro x y e
    rw [s]
    unfold gap
    omega

theorem radix_split {d : ℕ} (p : d < (m+1)*n) :
    ∃ q r, q ≤ m ∧ r < n ∧ d = q*n+r := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at p; omega)
  have h := Nat.div_add_mod d n
  rw [Nat.mul_comm] at h
  exact ⟨d/n,d%n,Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr p),Nat.mod_lt d hn,h.symm⟩

end GracefulTreeLabelingAndDecompositions
