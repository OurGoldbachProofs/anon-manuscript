module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

/-- Clearing a fixed denominator gives an integer-valued function preserving congruences. -/
def Scaled (P : Polynomial ℚ) (d : ℕ) (f : ℕ → ℤ) : Prop :=
  0 < d ∧ (∀ n : ℕ, (d : ℚ) * P.eval (n : ℚ) = (f n : ℚ)) ∧
  ∀ {n m a : ℕ}, n ≡ m [MOD a] → f n ≡ f m [ZMOD a]

theorem scaled (P : Polynomial ℚ) : ∃ d f, Scaled P d f := by
  induction P using Polynomial.induction_on' with
  | monomial e a =>
    refine ⟨a.den, fun n => a.num * (n : ℤ) ^ e, a.den_pos, ?_, ?_⟩
    · intro n
      rw [Polynomial.eval_monomial, ← mul_assoc, Rat.den_mul_eq_num]
      push_cast
      rfl
    · intro n m d h
      exact ((Int.natCast_modEq_iff.mpr h).pow e).mul_left a.num
  | add P Q hP hQ =>
    obtain ⟨d, f, hd, hf, hf'⟩ := hP
    obtain ⟨e, g, he, hg, hg'⟩ := hQ
    refine ⟨d * e, fun n => (e : ℤ) * f n + d * g n, Nat.mul_pos hd he, ?_, ?_⟩
    · intro n
      rw [Polynomial.eval_add]
      push_cast
      rw [← hf, ← hg]
      ring
    · intro n m a h
      exact ((hf' h).mul_left e).add ((hg' h).mul_left d)

variable {P : Polynomial ℚ} {d : ℕ} {f : ℕ → ℤ} {n m x u : ℕ}

theorem Scaled.value (h : Scaled P d f) (hx : P.eval (n : ℚ) = (x : ℚ)) :
    f n = ((d * x : ℕ) : ℤ) := by
  have H := h.2.1 n
  rw [hx] at H
  exact_mod_cast H.symm

/-- One integer value transfers along a progression, assuming positivity at the target. -/
theorem Scaled.transfer (h : Scaled P d f) (hm : n ≡ m [MOD d])
    (hx : P.eval (n : ℚ) = (x : ℚ)) (hp : 0 < P.eval (m : ℚ)) :
    ∃ y : ℕ, 0 < y ∧ P.eval (m : ℚ) = (y : ℚ) := by
  have hv : (d : ℤ) ∣ f m := by
    rw [← (h.2.2 hm).dvd_iff, h.value hx, Nat.cast_mul]
    exact dvd_mul_right _ _
  obtain ⟨y, hy⟩ := hv
  have hv' := h.2.1 m
  rw [hy] at hv'
  push_cast at hv'
  have hd : 0 < (d : ℚ) := Nat.cast_pos.mpr h.1
  have hval := mul_left_cancel₀ hd.ne' hv'
  rw [hval] at hp
  have hy' : 0 < y := Int.cast_pos.mp hp
  refine ⟨y.toNat, by omega, ?_⟩
  exact hval.trans (by exact_mod_cast (Int.toNat_of_nonneg hy'.le).symm)

/-- At a sufficiently large prime square an integral value is a multiple of
the square or coprime to it, according as the constant term vanishes or not. -/
theorem Scaled.prime_square (h : Scaled P d f) (hu : u.Prime)
    (hb : d + (f 0).natAbs < u) (hx : P.eval ((u ^ 2 : ℕ) : ℚ) = (x : ℚ)) :
    u ^ 2 ∣ x ∨ (u ^ 2).Coprime x := by
  have hzero : u ^ 2 ≡ 0 [MOD u ^ 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hm := h.2.2 hzero
  rw [h.value hx] at hm
  by_cases hc : f 0 = 0
  · left
    have hd := hu.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h.1 (by omega))
    apply (hd.pow_left 2).dvd_of_dvd_mul_left
    rw [hc] at hm
    exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hm)
  · right
    apply Nat.Coprime.pow_left
    apply hu.coprime_iff_not_dvd.mpr
    intro hux
    have hd : u ∣ u ^ 2 := by rw [pow_two]; exact dvd_mul_right _ _
    have huf : (u : ℤ) ∣ f 0 := (hm.of_dvd (Int.natCast_dvd_natCast.mpr hd)).dvd_iff.mp
      (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hux d))
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hc) (by omega : (f 0).natAbs < u)
      (Int.natCast_dvd.mp huf)

end Ese.Wall
