import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace VariableWeight
open Std Lean.Grind

theorem absorb (D e U L n : Nat) (h : D+e ≤ L+U) (hn : 4 ≤ n) :
    (D+e+U)+D ≤ n*L+4*U := by
  have hp := Nat.mul_le_mul_right L hn
  omega

theorem longWord (m d k P D N r u : Nat) (hk : k ≤ 3*d) (hd : 2*d ≤ N)
    (h : r*N ≤ k+P+u*N) (far : d ≤ 4*(P+D)) (hm : m ≤ d) :
    r*m ≤ u*m+7*(P+D) := by
  have g := Nat.mul_le_mul_left (r-u) hd
  have v := Nat.mul_le_mul_left (r-u) hm
  rw [Nat.mul_sub_right_distrib] at v
  rw [Nat.mul_sub_right_distrib (r) (u) N] at g
  rw [← Nat.mul_assoc, Nat.mul_comm (r-u) 2, Nat.mul_assoc] at g
  omega

theorem polynomial (K a e U N d k : Nat)
    (ha : a ≤ K) (n : 2*d+K ≤ N) (h : N+e ≤ k+a+U) :
    K-a+e ≤ k-2*d+U := by omega

theorem window (d K n : Nat) (lo : 2*d+K ≤ n) (hi : n ≤ 2*d+K) : n=2*d+K := by omega

theorem independence (j t K d : Nat) (h : 2*t*K ≤ d)
    (k : j ≤ 2*t) : j*K ≤ d := Nat.le_trans (Nat.mul_le_mul_right K k) h

theorem characterSieve (mass hits order : Nat) (pos : 0 < order)
    (moment : hits*order^2 ≤ mass*order) : hits*order ≤ mass := by
  rw [Nat.pow_two, ← Nat.mul_assoc] at moment
  exact Nat.le_of_mul_le_mul_right moment pos

theorem cutoff : 2*(1/3:Rat)>1/2 ∧ 1/3<(1/2:Rat) ∧
    (1/8:Rat)<1/2 ∧ (2/3:Rat)-1/2=1/6 := by decide +kernel

end VariableWeight
