import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

open Polynomial
noncomputable section

abbrev Chart := Option ℚ × ℚ

def On (f : ℚ[X]) (P : Chart) : Prop :=
  P.2 ^ 2 = match P.1 with
  | some x => f.eval x
  | none => f.coeff 6

def SmoothSix (f : ℚ[X]) : Prop := f.natDegree = 6 ∧ f.discr ≠ 0

def Bound21 (n : ℕ) : Prop :=
  ∀ f : ℚ[X], SmoothSix f → ∀ s : Finset Chart, (∀ P ∈ s, On f P) → s.card ≤ n

theorem discriminant {f : ℚ[X]} (hd : 0 < f.natDegree) (h : f.Separable) :
    f.discr ≠ 0 := by
  have hn := resultant_ne_zero f f.derivative h
  rw [natDegree_derivative, resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)] at hn
  exact right_ne_zero_of_mul hn

theorem infinity_iff (f : ℚ[X]) : (∃ y, On f (none, y)) ↔ IsSquare (f.coeff 6) := by
  change (∃ y : ℚ, y ^ 2 = f.coeff 6) ↔ _
  simp only [sq, IsSquare, eq_comm]

theorem infinity_pair {f : ℚ[X]} {a : ℚ} (h : f.coeff 6 = a ^ 2) (y : ℚ) :
    On f (none, y) ↔ y = a ∨ y = -a := by
  change y ^ 2 = f.coeff 6 ↔ _
  rw [h, sq_eq_sq_iff_eq_or_eq_neg]

theorem no_infinity {f : ℚ[X]} {n k : ℕ} (hc : f.coeff 6 = n)
    (lo : k * k < n) (hi : n < (k + 1) * (k + 1)) : ¬ ∃ y, On f (none, y) := by
  rw [infinity_iff, hc, Rat.isSquare_natCast_iff]
  rintro ⟨a, ha⟩
  have hk := Nat.eq_sqrt.mpr ⟨lo.le, hi⟩
  rw [ha, Nat.sqrt_eq] at hk
  exact lo.ne (by rw [hk, ha])

structure Six where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

def Six.poly (s : Six) : ℚ[X] :=
  C (s.a : ℚ) * X ^ 6 + C (s.b : ℚ) * X ^ 5 + C (s.c : ℚ) * X ^ 4 + C (s.d : ℚ) * X ^ 3 +
    C (s.e : ℚ) * X ^ 2 + C (s.f : ℚ) * X + C (s.g : ℚ)

theorem Six.top (s : Six) : s.poly.coeff 6 = s.a := by
  unfold Six.poly
  compute_degree!

theorem Six.degree (s : Six) (h : s.a ≠ 0) : s.poly.natDegree = 6 := by
  unfold Six.poly
  compute_degree!


theorem bezout {f u v : ℚ[X]} {c : ℤ} (hc : c ≠ 0)
    (h : u * f + v * derivative f = (c : ℚ[X])) : f.Separable := by
  have hn : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨C (c : ℚ)⁻¹ * u, C (c : ℚ)⁻¹ * v, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_intCast (C : ℚ →+* ℚ[X]) c, ← map_mul, inv_mul_cancel₀ hn, map_one]

end

end Ufc
