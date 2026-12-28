module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallDirichlet

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

/-- Substitution from an affine parameter to the denominator itself. -/
noncomputable def affine (q : ℕ) (b : ℤ) (P : Polynomial ℚ) : Polynomial ℚ :=
  P.comp ((Polynomial.X - Polynomial.C (b : ℚ)) * Polynomial.C (q : ℚ)⁻¹)

theorem eval_affine {q p t : ℕ} {b : ℤ} (hq : 0 < q)
    (he : (p : ℤ) = (q : ℤ) * (t : ℤ) + b) (P : Polynomial ℚ) :
    (affine q b P).eval (p : ℚ) = P.eval (t : ℚ) := by
  have he' : (p : ℚ) = (q : ℚ) * (t : ℚ) + (b : ℚ) := by exact_mod_cast he
  have hq' : (q : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  rw [affine, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, he', add_sub_cancel_right,
    mul_comm (q : ℚ), mul_assoc, mul_inv_cancel₀ hq', mul_one]

theorem square_coprime {q : ℕ} {b a : ℤ} (hb : IsCoprime b (q : ℤ))
    (hs : a ^ 2 ≡ b [ZMOD q]) : (a.natAbs ^ 2).Coprime q := by
  obtain ⟨u, hu⟩ := hs.symm.dvd
  have h : IsCoprime (a ^ 2) (q : ℤ) := by
    rw [show a ^ 2 = b + (q : ℤ) * u by omega, IsCoprime.add_mul_left_left_iff]
    exact hb
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp h

theorem extract_parameter {q p T : ℕ} {b : ℤ}
    (hp : q * T + b.natAbs < p) (hm : (p : ℤ) ≡ b [ZMOD q]) :
    ∃ t > T, (p : ℤ) = (q : ℤ) * (t : ℤ) + b := by
  obtain ⟨t, ht⟩ := hm.symm.dvd
  have hp' : (q : ℤ) * (T : ℤ) + (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hq : 0 ≤ (q : ℤ) := Nat.cast_nonneg _
  have hle := Int.le_natAbs (a := b)
  have ht' : (T : ℤ) < t := lt_of_mul_lt_mul_left (by omega) hq
  exact ⟨t.toNat, by omega, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩

/-- Arbitrarily large parameters producing primes defeat any prescribed triple,
even when the constant term of the progression is negative. -/
theorem missed_affine_prime {q k : ℕ} {b : ℤ} (hk : 0 < k) (hq : 0 < q)
    (hb : IsCoprime b (q : ℤ)) (hs : ∃ a : ℤ, a ^ 2 ≡ b [ZMOD q])
    (P Q R : Polynomial ℚ) (T : ℕ) :
    ∃ t > T, ∃ p : ℕ, p.Prime ∧ (p : ℤ) = (q : ℤ) * (t : ℤ) + b ∧
      ¬∃ x y z : ℕ, P.eval (t : ℚ) = (x : ℚ) ∧ Q.eval (t : ℚ) = (y : ℚ) ∧
        R.eval (t : ℚ) = (z : ℚ) ∧ Representation k p x y z := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨p, hp, hp', hm, h⟩ := missed_prime hk hq (square_coprime hb ha) ⟨a.natAbs, rfl⟩
    (affine q b P) (affine q b Q) (affine q b R) (q * T + b.natAbs)
  have hm' := Int.natCast_modEq_iff.mpr hm
  rw [Int.natCast_pow, Int.natAbs_sq] at hm'
  obtain ⟨t, ht, he⟩ := extract_parameter hp (hm'.trans ha)
  refine ⟨t, ht, p, hp', he, ?_⟩
  unfold Valid at h
  simp only [eval_affine hq he] at h
  exact h

end Ese.Wall
