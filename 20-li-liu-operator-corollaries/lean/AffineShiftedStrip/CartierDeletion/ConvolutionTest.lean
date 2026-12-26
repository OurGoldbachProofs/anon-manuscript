import AffineShiftedStrip.CartierDeletion.PrimeMoments

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace AffineShiftedStrip.CartierDeletion.PrimeMoments
open Std Lean.Grind

variable {R : Type} [CommRing R]

/-- The same identity in the polynomial and formal spectral algebras. -/
theorem vaughan (ms ml z logs short long : R)
    (inv : (ms+ml)*z=1) (deriv : z*(short+long)=logs) :
    ms*logs-ms*z*short+ml*z*long=long := by
  rw [← deriv]
  have h := congrArg (fun w => w*long) inv
  grind

theorem squared_vaughan (a b c x : R) (h : a-b+c=x) :
    x^2=a^2+b^2+c^2-2*a*b+2*a*c-2*b*c := by
  rw [← h]
  grind

theorem short_cut (d n i j k : Nat) (h : d ≤ n)
    (a : i ≤ (n-d)/2) (b : j ≤ (n-d)/2) (c : i+j+k=n) : d ≤ k := by
  omega

theorem two_long_slots (d n i j k : Nat) (h : d ≤ n) (g : n < 3*d)
    (a : (n-d)/2 < i) (b : (n-d)/2 < j) (c : i+j+k=n) :
    2*i < n+d ∧ 2*j < n+d ∧ k < d ∧ i < 2*d ∧ j < 2*d := by
  omega

/-- Each sorted residue set has a nonnegative base weight. -/
theorem wrap_budget (k N a b t : Nat)
    (total : k+b=a+t*N) (minimal : b ≤ a) : t*N ≤ k := by
  omega

theorem alias_exponent (d N k t : Nat)
    (cap : t*N ≤ k) : t*(N-2*d) ≤ k-2*d := by
  by_cases h : N ≤ 2*d
  · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]; omega
  cases t with
  | zero => simp
  | succ t =>
    rw [Nat.succ_mul] at cap ⊢
    have p := Nat.mul_le_mul_left t (Nat.sub_le N (2*d))
    omega

theorem alias_factor (q d N k t m : Nat) (hq : 1 ≤ q)
    (cap : t*N ≤ k) (hm : m ≤ q^(N-2*d)) : m^t ≤ q^(k-2*d) := by
  have h := Nat.pow_le_pow_left hm t
  rw [← Nat.pow_mul, Nat.mul_comm (N-2*d)] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right hq (alias_exponent d N k t cap))

theorem multiplicity_tail (u j C a : Nat) (b : u ≤ 2*C*(j+2*C))
    (hj : 1 ≤ j) :
    u^a ≤ (j*(2*C*(1+2*C)))^a := by
  have t : 2*C ≤ j*(2*C) := by
    have z := Nat.mul_le_mul_right (2*C) hj
    simpa using z
  have e := Nat.mul_le_mul_left (2*C) (show j+2*C ≤ j*(1+2*C) by grind)
  exact Nat.pow_le_pow_left (show u ≤ j*(2*C*(1+2*C)) by grind) a

theorem cutoff_empty (q d T : Nat) (hq : 1 ≤ q) (h : q^d < d^8)
    (t : T ≤ d) : q^T < d^8 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hq t) h

end AffineShiftedStrip.CartierDeletion.PrimeMoments
