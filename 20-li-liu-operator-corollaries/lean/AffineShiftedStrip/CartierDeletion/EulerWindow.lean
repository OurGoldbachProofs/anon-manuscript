import AffineShiftedStrip.CartierDeletion.ConvolutionTest

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace AffineShiftedStrip.CartierDeletion.EulerWindow
open Std Lean.Grind

/-- After u entries have become negative, the other m-u distinct
    nonnegative residues still pay a triangular baseline. -/
theorem triangular (m u : Nat) (hu : u ≤ m) :
    m*(m-1) ≤ (m-u)*(m-u-1)+2*(m*u) := by
  have h (k : Nat) : k*(k-1)+k=k^2 := by
    cases k <;> simp <;> grind
  have a := h (m-u)
  have b := h m
  have c : m=m-u+u := by omega
  have z : m^2=(m-u)^2 + 2*(m-u)*u+u^2 := by
    calc
      _ = (m-u+u)^2 := congrArg (fun x => x^2) c
      _ = _ := by grind
  have w := congrArg (fun x => 2*x*u) c
  grind

theorem signed_wrap (m u k b B p n r N t : Nat) (hm : m ≤ N)
    (low : B ≤ b+m*u)
    (weight : b+r*N=p) (shift : p ≤ B+k+t+n) (negative : n ≤ t) :
    (r-u)*N ≤ k+2*t := by
  have h := Nat.mul_le_mul_right u hm
  rw [Nat.sub_mul]
  have hm' : m*u ≤ u*N := by simpa [Nat.mul_comm] using h
  omega

theorem weighted_alias (q d N k r u m t : Nat) (hq : 1 ≤ q)
    (h : (r-u)*N ≤ k+2*t) (hm : m ≤ q^(N-2*d)) :
    m^r ≤ m^u*q^((k-2*d)+2*t) ∨ r < u := by
  by_cases he : r < u
  · exact .inr he
  left
  have b := PrimeMoments.alias_factor q d N (k+2*t) (r-u) m hq h hm
  have a := Nat.pow_le_pow_right hq (show k+2*t-2*d ≤ k-2*d+2*t by omega)
  calc
    m^r = m^(u+(r-u)) := congrArg (fun x => m^x) (by omega)
    _ ≤ _ := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_trans b a)

/-- An edge that introduces a new negative exponent started in the
    bottom K sites. This pays the weight m on such a transition. -/
theorem crossing (i j K : Int) (hj : j < 0) (hk : i ≤ j+K) :
    i < K := by omega

theorem moves (B k e n p t m h : Nat)
    (w : p+B ≤ B+k+t+n+e) (low : n ≤ t) (holes : e ≤ m*h) :
    p ≤ k+2*t+m*h := by omega

theorem large_slots (d n k : Nat) (hd : 1 ≤ d) (hn : 3*d ≤ n)
    (hk : 8*k ≤ n) : 2*k+d ≤ n := by omega

theorem prime_supply (mass small bad J : Nat)
    (old : 8*small ≤ mass) (loss : 8*bad ≤ mass) (many : 8*J ≤ mass) :
    2*(mass-small-bad) ≥ mass+2*small ∧ 2*J ≤ mass-small-bad := by omega

variable {R : Type} [CommRing R]

/-- A single new degree affects the logarithmic derivative linearly.
    The next proper multiple is a separate constraint. -/
theorem new_degree (j x y target prior : R) (h : j*(x+y)=target-prior) :
    prior+j*x+j*y=target := by grind

theorem two_vectors (x y : R) (unit : x^2+y^2=1) :
    x^2+(-y)^2=1 ∧ y+(-y)=0 ∧ x+x=2*x := by grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem retained (mass m peak : R)
    (h : 0 ≤ m) (w : 0 ≤ mass) (bound : m ≤ 2*peak) :
    mass*m^4 ≤ 16*mass*peak^4 := by
  have hu : 0 ≤ peak := by grind
  have z := OrderedRing.mul_nonneg (show 0 ≤ 2*peak-m by grind) (show 0 ≤ 2*peak+m by grind)
  have hu2 := OrderedRing.mul_nonneg hu hu
  have hm2 := OrderedRing.mul_nonneg h h
  have z' := OrderedRing.mul_nonneg (show 0 ≤ 4*peak^2-m^2 by grind)
    (show 0 ≤ 4*peak^2+m^2 by grind)
  have v := OrderedRing.mul_nonneg w z'
  grind

end AffineShiftedStrip.CartierDeletion.EulerWindow
