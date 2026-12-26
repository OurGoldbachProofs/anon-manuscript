import EulerWindow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

namespace GrowingEuler
open Std Lean.Grind
variable {R : Type} [CommRing R]

theorem shift_balance (m u k b B p n r N up down : Nat) (hm : m ≤ N)
    (low : B ≤ b+m*u)
    (weight : b+r*N=p) (shift : p+down ≤ B+k+up+n) (negative : n ≤ down) :
    (r-u)*N ≤ k+up := by
  have hm' : m*u ≤ u*N := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right u hm
  rw [Nat.sub_mul]
  omega

theorem one_sided_alias (q d N k r u m up down : Nat)
    (hq : 1 ≤ q) (hm0 : 1 ≤ m)
    (h : (r-u)*N ≤ k+up) (hm : m ≤ q^(N-2*d)) :
    m^r ≤ m^(2*u)*q^((k-2*d)+(up+down)) := by
  have b := PrimeMoments.alias_factor q d N (k+up) (r-u) m hq h hm
  have a := Nat.pow_le_pow_right hq (show k+up-2*d ≤ k-2*d+(up+down) by omega)
  calc
    m^r ≤ m^(2*u+(r-u)) := Nat.pow_le_pow_right hm0 (by omega)
    _ ≤ _ := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_trans b a)

theorem shift_ratio (a i j : Nat) (h : j ≤ i+a) :
    1+j ≤ (1+i)*(1+a) := by
  have := Nat.zero_le (i*a)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem weighted_entry (a i j : Nat) (h : i+j ≤ a) :
    i*(1+j) ≤ a*(1+a) := Nat.mul_le_mul (by omega) (by omega)

theorem denominator_series (k : Nat) :
    (k+1)*(k+2) ≤ (k+2)^2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

theorem nonnegative_cost (d m k h t K U n p : Nat)
    (hm : d=m+1) (hd : 3 ≤ d)
    (cap : k ≤ 3*d) (size : K ≤ m) (pos : U ≤ K*t)
    (neg : n ≤ K*t) (outside : p ≤ k+U+n+m*h) :
    p ≤ m*(6+2*t+h) := by
  have := Nat.mul_le_mul_right t size
  have e : m*(6+2*t+h)=m*6+2*(m*t)+m*h := by grind
  omega

theorem scalar_obstruction {A : Type} [CommRing A]
    (domain : ∀ x y : A, x*y=0 → x=0 ∨ y=0)
    (a s : A) (ne : a ≠ 1) (action : a*s=s) : s=0 := by
  have := domain (a-1) s (by grind)
  grind

theorem fourth_cost (a b : R) :
    2*a^2*b = a^4+b^2-(a^2-b)^2 := by grind

theorem character_translation (x y c t : R) :
    (x+c)^2+(y+t)^2-(x^2+y^2)=2*(c*x+t*y)+c^2+t^2 := by grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem bandwidth (c a p : R) (hc : 0 < c) (hs : 3*c < 1)
    (ha : 12*a=3*c+1) (hp : 2*p=1+6*a) :
    c < 2*a ∧ 6*a < p ∧ p < 1 ∧ 2*(p-3*a) > c ∧
    3*a < 1 ∧ c < 1 ∧ 0 < a := by grind

theorem true_bandwidth (c a p : R) (h1 : c ≤ 2*a)
    (h2 : 6*a < p) (ha : 0 ≤ a) : 6*a+c < 2*p := by grind

theorem fourth_absorbs (w c M : R)
    (hw : 0 ≤ w) (slack : c ≤ M)
    (fourth : M ≤ w^3) : c*w ≤ w^4 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ w^3-c by grind) hw
  grind

theorem powers_tail (a b j : R)
    (ha : 5*a ≤ 2*j) (hb : b ≤ 2*a) :
    10*(b-j) ≤ 10*a-6*j ∧ 10*(a-j) ≤ -6*j := by grind

theorem resonance (n δ m p : R) (pos : 0 ≤ δ) (size : n ≤ 3*m)
    (low : 6*δ ≤ 1) (shift : m-p ≤ n*δ) (hm : 0 ≤ m) :
    m ≤ 2*p := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 3*m-n by grind) pos
  have := OrderedRing.mul_nonneg hm (show 0 ≤ 1-6*δ by grind)
  grind

end GrowingEuler
