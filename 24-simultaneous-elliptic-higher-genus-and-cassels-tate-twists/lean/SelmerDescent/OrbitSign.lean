import SelmerDescent.Weil
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.OrbitSign
open Module LinearMap
noncomputable section

open Finset
variable {I : Type} (S : Finset I) (negative : I → Bool)
def sign (b : Bool) : ℤ := if b then -1 else 1

theorem product_parity :
    ∏ i ∈ S, sign (negative i) = (-1:ℤ) ^ (S.filter fun i => negative i = true).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, ih]
    cases e : negative i <;> simp [sign, filter_insert, e,
      hi,pow_succ,mul_comm]

theorem sum_sign :
    ∑ i ∈ S, sign (negative i) = (S.card:ℤ) - 2 * (S.filter fun i => negative i = true).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, ih]
    cases e : negative i <;>
      simp only [filter_insert, e, sign, card_insert_of_notMem hi] <;>
      simp [hi] <;> ring

def period (b : Bool) : ℤ :=
  sign b * (2 + 2 * sign b + 4 * ∑ i ∈ S, sign (negative i))

theorem normalized (b : Bool) (H : ℤ) (size : H = 8 * (1+(S.card:ℤ))) :
    sign b * period S negative b =
      H / 2 - 4 * (if b then 1 else 0) - 8 * (S.filter fun i => negative i = true).card := by
  rw [period,sum_sign]
  cases b <;> simp [sign] <;> omega

theorem next_bit (b : Bool) (H : ℤ) (size : H = 8 * (1+(S.card:ℤ))) (u : ℕ)
    (branch : H = 16 * (u:ℤ) + 8 * (if b then 1 else 0)) :
    (16 : ℤ) ∣ period S negative b ↔
      ∏ i ∈ S, sign (negative i) = (-1:ℤ)^u := by
  rw [product_parity]
  have par (m : ℕ) : (-1:ℤ)^m = if m % 2 = 0 then 1 else -1 := by
    have e := Nat.mod_add_div m 2
    calc
      _ = (-1:ℤ)^(m%2+2*(m/2)) := congrArg ((-1:ℤ)^·) e.symm
      _ = _ := by
        rw [pow_add,pow_mul]
        norm_num
        rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with h|h <;> simp [h]
  rw [par,par,Int.dvd_iff_emod_eq_zero]
  have h := normalized S negative b H size
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, neg_mul,one_mul] at h branch <;>
    split_ifs <;> norm_num <;> omega

section Theta
variable {R : Type} [CommRing R]

def residual (a b c d e : R) : R :=
  a^2*b - 2*a^2*d - 3*a*b*c + a*b*d + 6*a*c*d - a*c + a*d - b^2 +
    2*b*c^2 + 2*b*c + 2*b*d - b*e - 5*c^2*d + c^2 - 5*c*d + 2*d*e

set_option maxHeartbeats 1600000 in
theorem theta_identity (a b c d e r s t : R)
    (h₁ : a^2 - 2*a*c - b^2 - b + 2*c^2 + c = 0)
    (h₂ : b^2 - 2*b*d - c^2 - c + 2*d^2 + d = 0)
    (hr : b^2 - c = 2*r) (hs : c^2 - d = 2*s) (ht : d^2 - e = 2*t) :
    let A := 1 + 2*a
    let B := 1 + 2*b
    let C := 1 + 2*c
    let D := 1 + 2*d
    let V := 2*C - A
    let J := 2*D - B
    let P := A - B + 2*C - 1
    let Q := V - B + 2*C - 1
    (4*A*C - 3*A^2 + 4*A*B - 5*V^2 - 32*(c-e))*J - 4*(P*J - Q*V) =
      64 * (residual a b c d e - a*r + (b+1)*s - t) := by
  dsimp only
  unfold residual
  linear_combination -16*h₁ + 16*h₂ - 32*a*hr + 32*(b+1)*hs - 32*ht

theorem class_number_criterion (T H F y δ : ℤ)
    (law : 16 ∣ T - (H/2 - F + 8*(y+δ)))
    (hH : H % 16 = 8*δ) (hT : 8 ∣ T) :
    F % 8 = 4*δ ∧ (16 ∣ T ↔ 2 ∣ H/16 + F/8 + y + δ) := by
  omega

end Theta
end
end SelmerDescent.OrbitSign
