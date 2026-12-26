import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.SmallOddP.HasseCartier

open Polynomial

variable {F : Type*} [Field F]

noncomputable def wr (B U : F[X]) : F[X] := B * derivative U - derivative B * U

theorem powerFactor (B U R : F[X]) (k : ℕ) :
    wr B (U * R ^ (k+1)) =
      R ^ k * (B * (derivative U * R + ((k : F[X]) + 1) * U * derivative R)
        - derivative B * U * R) := by
  unfold wr
  rw [derivative_mul, derivative_pow_succ, map_add, map_one, C_eq_natCast, pow_succ]
  ring

variable (p : ℕ) [CharP F p]

theorem frobeniusDerivative (U : F[X]) : derivative (U ^ p) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero F p, map_zero, zero_mul, zero_mul]

theorem shiftInvariant (B U Z : F[X]) : wr B (U + B * Z ^ p) = wr B U := by
  unfold wr
  rw [map_add, derivative_mul, frobeniusDerivative p]
  ring

theorem stripAuxiliary (B U Q L Z : F[X])
    (hu : U = Q ^ p * L + B * Z ^ p) :
    wr B U = Q ^ p * wr B L := by
  rw [hu, shiftInvariant p]
  unfold wr
  rw [derivative_mul, frobeniusDerivative p]
  ring

theorem shiftedNumerator (B U P Z : F[X]) (hp : 1 ≤ p) :
    wr B ((U + B * P ^ (p-1) * Z ^ p) * P) = wr B (U * P) := by
  have h : P ^ (p-1) * P = P ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [show (U + B * P ^ (p-1) * Z ^ p) * P = U * P + B * (P * Z) ^ p by
        rw [mul_pow, ← h]; ring, shiftInvariant p]

theorem pelletMultiplier (B C P : F[X]) (hp : 2 ≤ p) :
    wr (B * P ^ (p-1)) C = P ^ (p-2) * wr B (C * P) := by
  have hk : p-1+1 = p := Nat.sub_add_cancel (by omega)
  have he : ((p-1 : ℕ) : F) + 1 = 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hk, CharP.cast_eq_zero F p]
  have hpow : P ^ (p-1) = P ^ (p-2) * P := by
    rw [← pow_succ, show p-2+1 = p-1 by omega]
  unfold wr
  rw [derivative_mul, derivative_pow, eq_neg_of_add_eq_zero_left he, map_neg, map_one,
      show p-1-1 = p-2 by omega, hpow, derivative_mul]
  ring

theorem lowHasse (hp : p.Prime) (Z : F[X]) {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    hasseDeriv k (Z ^ p) = 0 := by
  have hfac : (k.factorial : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p, hp.dvd_factorial]
    exact Nat.not_le.mpr hkp
  have hz : (derivative (R := F))^[k] (Z ^ p) = 0 := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hl, Function.iterate_succ_apply, frobeniusDerivative p]
    exact Function.iterate_fixed (map_zero derivative) l
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul,
    ← C_eq_natCast] at hz
  exact (mul_eq_zero.mp hz).resolve_left (fun h => hfac (Polynomial.C_injective (h.trans (map_zero Polynomial.C).symm)))

theorem quotientRule (A B C D t : F[X]) :
    wr (B + D * t) (A + C * t) =
      wr B A + (wr B C + wr D A) * t + wr D C * t ^ 2 +
        (B * C - D * A) * derivative t := by
  unfold wr
  simp only [map_add, derivative_mul]
  ring

end ExactOddAsymptotic.SmallOddP.HasseCartier
