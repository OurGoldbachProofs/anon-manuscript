module

public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallTransfer
public import ErdosStrausSierpinskiAndEgyptianSystems.EseWallSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Ese.Wall

/-- Evaluation of three rational polynomials as positive integer denominators. -/
def Valid (k n : ℕ) (P Q R : Polynomial ℚ) : Prop :=
  ∃ x y z : ℕ, P.eval (n : ℚ) = (x : ℚ) ∧ Q.eval (n : ℚ) = (y : ℚ) ∧
    R.eval (n : ℚ) = (z : ℚ) ∧ Representation k n x y z

noncomputable def residual (k : ℕ) (P Q R : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.C (4 * (k : ℚ)) * P * Q * R - Polynomial.X * (P * Q + P * R + Q * R)

theorem residual_zero {k n x y z : ℕ} {P Q R : Polynomial ℚ}
    (hx : P.eval (n : ℚ) = (x : ℚ)) (hy : Q.eval (n : ℚ) = (y : ℚ))
    (hz : R.eval (n : ℚ) = (z : ℚ)) :
    (residual k P Q R).eval (n : ℚ) = 0 ↔
      4 * k * x * y * z = n * (x * y + x * z + y * z) := by
  simp only [residual, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, hx, hy, hz, sub_eq_zero]
  norm_cast

/-- One polynomial triple fails on every sufficiently large integer in a
progression through a sufficiently large prime square. -/
theorem misses_square_progressions {k : ℕ} (hk : 0 < k) (P Q R : Polynomial ℚ) :
    ∃ d b : ℕ, 0 < d ∧ ∀ {p u : ℕ}, u.Prime → b < p → b < u → p ≡ u ^ 2 [MOD d] →
      ¬Valid k p P Q R := by
  obtain ⟨d₁, b₁, hd₁, hp⟩ := transfer P
  obtain ⟨d₂, b₂, hd₂, hq⟩ := transfer Q
  obtain ⟨d₃, b₃, hd₃, hr⟩ := transfer R
  obtain ⟨b, he⟩ := stable (residual k P Q R)
  refine ⟨d₁ * d₂ * d₃, b₁ + b₂ + b₃ + b + 4 * k, by positivity, ?_⟩
  intro p u hu h₁ h₂ hm h
  obtain ⟨x, y, z, hx, hy, hz, hx', hy', hz', hxyz⟩ := h
  have hs : 4 * k < u ^ 2 := lt_of_lt_of_le (by omega : 4 * k < u) (Nat.le_self_pow (by decide) u)
  have hd : ¬u ^ 2 ∣ 4 * k := Nat.not_dvd_of_pos_of_lt (by positivity) hs
  have he' := (he p (u ^ 2) (by omega)
    (lt_of_lt_of_le (by omega : b < u) (Nat.le_self_pow (by decide) u))).2
    ((residual_zero hx hy hz).mpr hxyz)
  obtain ⟨a, ha, ha', ha''⟩ := hp hu (by omega) (by omega)
    ((hm.of_mul_right d₃).of_mul_right d₂) hx' hx
  obtain ⟨b', hb, hb', hb''⟩ := hq hu (by omega) (by omega)
    ((hm.of_mul_right d₃).of_mul_left d₁) hy' hy
  obtain ⟨c, hc, hc', hc''⟩ := hr hu (by omega) (by omega)
    (hm.of_mul_left (d₁ * d₂)) hz' hz
  have heq := (residual_zero ha' hb' hc').mp he'
  exact square hk (by omega) rfl hd ⟨ha, hb, hc, heq⟩ ha'' hb'' hc''

/-- The denominator modulus and threshold can be chosen uniformly over any
finite list, without imposing a common degree or integrality condition. -/
theorem finite_progressions {k : ℕ} (hk : 0 < k)
    (L : List (Polynomial ℚ × Polynomial ℚ × Polynomial ℚ)) :
    ∃ d b : ℕ, 0 < d ∧ ∀ {p u : ℕ}, u.Prime → b < p → b < u → p ≡ u ^ 2 [MOD d] →
      ∀ P Q R : Polynomial ℚ, (P, Q, R) ∈ L → ¬Valid k p P Q R := by
  induction L with
  | nil => exact ⟨1, 0, by decide, fun _ _ _ _ _ _ _ h => by simp at h⟩
  | cons T L ih =>
    obtain ⟨P, Q, R⟩ := T
    obtain ⟨d, b, hd, HT⟩ := misses_square_progressions hk P Q R
    obtain ⟨e, a, he, HL⟩ := ih
    refine ⟨d * e, max a b, Nat.mul_pos hd he, ?_⟩
    intro p u hu hp hu' hm P' Q' R' h
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact HT hu (by omega) (by omega) (hm.of_mul_right e)
    · exact HL hu (by omega) (by omega) (hm.of_mul_left d) P' Q' R' h

end Ese.Wall
