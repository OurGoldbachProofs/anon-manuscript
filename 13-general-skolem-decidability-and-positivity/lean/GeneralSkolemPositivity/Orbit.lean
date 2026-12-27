import GeneralSkolemPositivity.Arithmetic
import GeneralSkolemPositivity.Blocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralSkolemPositivity

/-- Encoding with a single free lattice direction. The multiplier a is
a positive integer character on the nonnegative orthant. -/
theorem active_encoding (p : ℤ) (a : ℕ) (ha : 0 < a) :
    (∃ t : ℕ, (t : ℤ)^2 = (1 - 2*p^2) * (a : ℤ)^2) ↔ p = 0 := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    have hp : 1 ≤ p ^ 2 := by
      have := sq_pos_of_ne_zero h
      omega
    have h' : (1 - 2*p^2) * (a : ℤ)^2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith only [h', ht, sq_nonneg (t : ℤ)]
  · rintro rfl
    exact ⟨a, by ring⟩

theorem rank_one_reduction {X : Type*} (P : X → ℤ) (A : X → ℕ)
    (ha : ∀ z, 0 < A z) :
    (∃ z, P z = 0) ↔
      ∃ z, ∃ t : ℕ, 0 < t ∧ (t : ℤ)^2 - (1 - 2*P z^2) * (A z : ℤ)^2 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, A z, ha z, by rw [hz]; ring⟩
  · rintro ⟨z, t, _, h⟩
    exact ⟨z, (active_encoding (P z) (A z) (ha z)).mp ⟨t, sub_eq_zero.mp h⟩⟩

theorem unbounded_offset (t : ℕ) :
    let x : ℕ := 2 ^ t
    let y := x + t
    x * 2 ^ x = 2 ^ y ∧ y - x = t := by
  dsimp
  rw [pow_add, mul_comm, Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

/-- Elimination for two nonconstant prefactors after slope matching.
The two-level input consists of the tube estimate and the height estimate
for a separated pair of linear factors. -/
theorem offset_cutoff {t M a b c d : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (tube : t ≤ a * Real.log (M + 2) + b)
    (factors : Real.log (M + 2) ≤ c * Real.log (t + 2) + d) :
    t < (1 + (a * c + (a * d + b) + 2)) ^ 2 := by
  have h : 1 * t ≤ a*c * Real.log (t+2) + (a*d+b) := by
    linarith only [tube, mul_le_mul_of_nonneg_left factors ha]
  simpa using stop_real ht (by norm_num : (0 : ℝ) < 1)
    (mul_nonneg ha hc) (by positivity : 0 ≤ a*d+b) h

/-- This is the exact AP substitution in a matched pair of powers. -/
theorem offset_equation {K : Type} [Field K] (a b : Kˣ)
    {p q : ℕ} (rel : a^p = b^q) (i j u v : ℕ) (P Q : ℕ → K) :
    P (i+p*u) * (a : K) ^ (i+p*u) = Q (j+q*v) * (b : K) ^ (j+q*v) ↔
    (P (i+p*u) * (a : K)^i) * ((a : K)^p) ^ ((u : ℤ) - v) =
      Q (j+q*v) * (b : K)^j := by
  have he : (a : K)^p = (b : K)^q := by exact_mod_cast rel
  have ha : (a : K)^p ≠ 0 := pow_ne_zero p a.ne_zero
  rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast, ← mul_div_assoc,
    div_eq_iff (pow_ne_zero v ha), pow_add, pow_add, pow_mul, pow_mul, ← he, mul_assoc, mul_assoc]

/-- Residue classes reduce a single remaining root to a geometric family. -/
theorem one_root_family {K : Type} [Field K] (w γ A : K) (hγ : γ ≠ 0)
    (t r e : ℕ) :
    w ^ e = A * γ ^ (r + e*t) ↔ (w / γ ^ t) ^ e = A * γ ^ r := by
  rw [div_pow, div_eq_iff (by positivity), ← pow_mul, mul_comm t e, pow_add, mul_assoc]

#print axioms active_encoding
#print axioms rank_one_reduction
#print axioms unbounded_offset
#print axioms offset_cutoff
#print axioms offset_equation
#print axioms one_root_family

end GeneralSkolemPositivity
