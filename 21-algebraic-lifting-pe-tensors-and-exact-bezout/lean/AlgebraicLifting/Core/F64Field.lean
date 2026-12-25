import Mathlib

/-! The binary field in the polynomial basis associated to a primitive sextic. -/

noncomputable section
namespace AlgebraicLifting.Core.F64
open Polynomial

def modulus : (ZMod 2)[X] := X ^ 6 + X + 1

theorem degree : modulus.natDegree = 6 := by unfold modulus; compute_degree!

abbrev K := AdjoinRoot modulus

def g : K := AdjoinRoot.root modulus

instance : NeZero modulus.natDegree := ⟨by rw [degree]; decide⟩

instance : CharP K 2 := by
  have := AdjoinRoot.nontrivial modulus
    (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [degree]; decide)))
  exact CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) K) 2 (by decide)

theorem rel : g ^ 6 = g + 1 := by
  have h := AdjoinRoot.mk_self (f := modulus)
  conv_lhs at h => rhs; unfold modulus
  apply CharTwo.add_eq_zero.mp
  simpa [g, add_assoc] using h

theorem g8 : g ^ 8 = g ^ 3 + g ^ 2 := by
  rw [show 8 = 6 + 2 by rfl, pow_add, rel]; ring

theorem g16 : g ^ 16 = g + 1 + g ^ 4 := by
  rw [show 16 = 8 * 2 by rfl, pow_mul, g8, add_pow_char, ← pow_mul, ← pow_mul, rel]

theorem g32 : g ^ 32 = g ^ 3 + 1 := by
  rw [show 32 = 16 * 2 by rfl, pow_mul, g16, add_pow_char, add_pow_char, one_pow,
    ← pow_mul, g8]
  grind

theorem g64 : g ^ 64 = g := by
  rw [show 64 = 32 * 2 by rfl, pow_mul, g32, add_pow_char, ← pow_mul, rel, one_pow,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem irreducible : Irreducible modulus := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [degree]; decide), degree,
    Nat.card_eq_fintype_card, ZMod.card]
  constructor
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
    exact sub_eq_zero.mpr g64
  intro m hm hne
  have h : m = 1 ∨ m = 2 ∨ m = 3 := by
    have h := Nat.le_of_dvd (by decide : 0 < 6) hm
    interval_cases m <;> simp_all
  unfold modulus
  rcases h with rfl|rfl|rfl
  · exact ⟨1, X + X^2 + X^3 + X^4 + 1, by grind⟩
  · exact ⟨X^2 + X^3 + 1, X + X^4 + X^5 + 1, by grind⟩
  · exact ⟨X + X^3 + X^4 + X^6 + 1, X + X^2 + X^4, by grind⟩

instance : Fact (Irreducible modulus) := ⟨irreducible⟩

instance : Fintype K := by
  have : Module.Finite (ZMod 2) K := .of_basis (AdjoinRoot.powerBasis irreducible.ne_zero).basis
  have : Finite K := Module.finite_of_finite (ZMod 2)
  exact Fintype.ofFinite K

theorem card : Fintype.card K = 64 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    (AdjoinRoot.powerBasis irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim, degree]
  decide

theorem gn : g ≠ 0 := by intro h; have := rel; simp [h] at this

theorem g63 : g ^ 63 = 1 := by
  exact mul_right_cancel₀ gn (by rw [← pow_succ, g64, one_mul])

theorem order : orderOf g = 63 := by
  apply orderOf_eq_of_pow_and_pow_div_prime g63
  intro p hp h
  have hsmall : ∀ p : Fin 64, Nat.Prime p.val → p.val ∣ 63 → p.val = 3 ∨ p.val = 7 := by
    decide +kernel
  have hmem := hsmall ⟨p, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ hp h
  rcases hmem with rfl|rfl
  · change g ^ 21 ≠ 1
    intro h21
    have := rel
    grind
  · change g ^ 9 ≠ 1
    intro h9
    have := rel
    grind

end AlgebraicLifting.Core.F64
