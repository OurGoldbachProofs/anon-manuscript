import Char2Symplectic.PrimaryPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Jet
open Polynomial

variable {R : Type*} [Ring R]

/-- Ordered terms with one and two insertions, respectively. -/
def first (A B : R) : ℕ → R
  | 0 => 0
  | n+1 => A * first A B n + B * A^n

def second (A B : R) : ℕ → R
  | 0 => 0
  | n+1 => A * second A B n + B * first A B n

theorem movePower (a b : R[X]) (k : ℕ) :
    a * (X^k * b) = X^k * (a*b) := by
  rw [← mul_assoc,← X_pow_mul,mul_assoc]

theorem insertTerm (a b : R[X]) (k : ℕ) :
    X^3 * a * (X^k * b) = X^(3+k) * (a*b) := by
  rw [mul_assoc,movePower,← mul_assoc,pow_add]

/-- No commutation among the matrix coefficients is assumed. -/
theorem twoInsertions (A B : R[X]) (n : ℕ) :
    ∃ E : R[X], (A + X^3 * B)^n = A^n +
      X^3 * first A B n + X^6 * second A B n + X^9 * E := by
  induction n with
  | zero => exact ⟨0,by simp [first,second]⟩
  | succ n ih =>
    obtain ⟨E,e⟩ := ih
    refine ⟨A*E+B*second A B n+X^3*(B*E),?_⟩
    rw [pow_succ',e,add_mul]
    simp only [mul_add,first,second,pow_succ' A]
    rw [insertTerm,insertTerm,insertTerm,movePower A,movePower A,movePower A]
    rw [show (X : R[X])^(3+9) = X^9 * X^3 by rw [← pow_add]]
    simp only [mul_assoc]
    abel

theorem above (p : R[X]) (k n : ℕ) (lt : n < k) :
    (X^k * p).coeff n = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have h : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [coeff_X_pow,ite_eq_right (show x.1 ≠ k by omega),zero_mul]

theorem eighth (A : R) (B : R[X]) (n : ℕ) :
    (((C A + X^3 * B)^n).coeff 8) =
      (first (C A) B n).coeff 5 + (second (C A) B n).coeff 2 := by
  obtain ⟨E,e⟩ := twoInsertions (C A) B n
  rw [e,coeff_add,coeff_add,coeff_add,above E 9 8 (by decide),
      coeff_X_pow_mul _ 3 5,coeff_X_pow_mul _ 6 2,← map_pow,coeff_C]
  simp

variable [CharP R 2]

theorem square (x y : R) (h : Commute x y) : (x+y)^2 = x^2+y^2 := by
  rw [pow_two,add_mul,mul_add,mul_add,h.eq,pow_two,pow_two,
    add_assoc,← add_assoc (y*x),CharTwo.add_self_eq_zero,zero_add]

theorem fourth (x y : R) (h : Commute x y) : (x+y)^4 = x^4+y^4 := by
  rw [show 4=2*2 by decide,pow_mul,square _ _ h,square _ _ (h.pow_pow 2 2),
    pow_mul,pow_mul]

theorem sixteenth (x y : R) (h : Commute x y) : (x+y)^16 = x^16+y^16 := by
  rw [show 16=4*4 by decide,pow_mul,fourth _ _ h,fourth _ _ (h.pow_pow 4 4),
    pow_mul,pow_mul]

theorem fourthDrop (x e : R) (h : Commute (x^4) (e^3*x)) (hx : Commute e x) :
    (x^4 + e^3*x)^4 = x^16 + e^12*x^4 := by
  rw [fourth _ _ h,← pow_mul,(hx.pow_left 3).mul_pow,← pow_mul]

/-- Diagonal specialization of the two inverse variables. The scalar
shift has order two, all other increments have order at least three.
The equation is necessary for the matrix polynomial to vanish to
order nine. B may itself be a polynomial with matrix coefficients. -/
theorem forcedFourth (A e c : R) (B : R[X])
    (vanish : let T := C A + X^3*B + X^2
              (T^16 + C (e^12)*T^4 + C c).coeff 8 = 0) :
    ((first (C A) B 16).coeff 5 + (second (C A) B 16).coeff 2) +
      e^12 * ((first (C A) B 4).coeff 5 + (second (C A) B 4).coeff 2) =
      e^12 := by
  let U := C A + X^3*B
  have h : Commute U (X^2) := ((commute_X U).pow_left 2).symm
  change ((U + X^2)^16 + C (e^12)*(U + X^2)^4 + C c).coeff 8 = 0 at vanish
  rw [sixteenth _ _ h,fourth _ _ h,← pow_mul,← pow_mul,coeff_add,coeff_add,
    coeff_C_mul,coeff_add,coeff_add,coeff_X_pow,coeff_X_pow,coeff_C] at vanish
  dsimp only [U] at vanish
  rw [eighth,eighth] at vanish
  simp only [Nat.reduceMul, ite_eq_right (show (8:ℕ) ≠ 32 by decide), OfNat.ofNat_ne_zero, ↓reduceIte, add_zero] at vanish
  rw [mul_add,mul_one,← add_assoc] at vanish
  exact (eq_neg_of_add_eq_zero_left vanish).trans
    (neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero _))

end Char2Symplectic.Jet
