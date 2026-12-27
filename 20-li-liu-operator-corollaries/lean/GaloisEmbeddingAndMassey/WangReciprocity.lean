import GaloisEmbeddingAndMassey.WangLocal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Wang

/-- A character written additively, extended arbitrarily at zero.
The calculation uses no continuity assumptions. -/
structure LocalChar (F : Type*) [Field F] (m : ℕ) where
  value : F → ZMod m
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → value (x * y) = value x + value y

variable {F : Type*} [Field F] {m d : ℕ}

theorem char_power (χ : LocalChar F m) {x : F} (hx : x ≠ 0) (n : ℕ) :
    χ.value (x ^ n) = (n : ZMod m) * χ.value x := by
  induction n with
  | zero =>
    have h := χ.mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | succ n ih =>
    rw [pow_succ, χ.mul _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem odd_place_kills [CharZero F] (χ : LocalChar F (8 * d)) (h : ∃ x : F, x ^ 8 = 16) :
    χ.value (16 ^ d) = 0 := by
  obtain ⟨x, hx⟩ := h
  have hn : x ≠ 0 := by intro h'; rw [h'] at hx; norm_num at hx
  rw [← hx, ← pow_mul, char_power χ hn, ZMod.natCast_self, zero_mul]

theorem half_turn (hd : 0 < d) (x : ZMod (8 * d)) :
    (↑(4 * d : ℕ) : ZMod (8 * d)) * x = 0 ↔ Even x.val := by
  have : NeZero (8 * d) := ⟨by omega⟩
  conv => lhs; lhs; rhs; rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  conv => lhs; lhs; rw [show 8 * d = 4 * d * 2 by ring]
  rw [Nat.mul_dvd_mul_iff_left (by omega), Nat.dvd_iff_mod_eq_zero, Nat.even_iff]

/-- Reciprocity on the principal idèle of 2^(4d) leaves only the dyadic term.
The finite index type contains every contributing odd place. -/
theorem reciprocity {ι : Type*} [Fintype ι] (p : ι → ℕ) [hp : ∀ i, Fact (p i).Prime]
    (ho : ∀ i, p i ≠ 2) (χ : LocalChar ℚ_[2] (8 * d)) (ρ : LocalChar ℝ (8 * d))
    (ψ : ∀ i, LocalChar ℚ_[p i] (8 * d))
    (principal : χ.value (16 ^ d) + ρ.value (16 ^ d) + ∑ i, (ψ i).value (16 ^ d) = 0) :
    χ.value (16 ^ d) = 0 := by
  have hz : ∀ i, (ψ i).value (16 ^ d) = 0 :=
    fun i => odd_place_kills (ψ i) (odd_local (p i) (ho i))
  simpa [hz, odd_place_kills ρ real_root] using principal

theorem compatible_iff (hd : 0 < d) (χ : LocalChar ℚ_[2] (8 * d)) :
    χ.value (16 ^ d) = 0 ↔ Even (χ.value 2).val := by
  rw [show (16 : ℚ_[2]) = 2 ^ 4 by norm_num, ← pow_mul,
    char_power χ (by norm_num : (2 : ℚ_[2]) ≠ 0), half_turn hd]

noncomputable def unramified (m : ℕ) : LocalChar ℚ_[2] m where
  value x := (x.valuation : ZMod m)
  mul x y hx hy := by rw [Padic.valuation_mul hx hy, Int.cast_add]

theorem ur_eight : (unramified 8).value 16 = 4 ∧ (4 : ZMod 8) ≠ 0 := by
  change (Padic.valuation (16 : ℚ_[2]) : ZMod 8) = 4 ∧ _
  rw [dyadic_valuation]
  decide +kernel

theorem ur_sixteen : (unramified 16).value 256 = 8 ∧ (8 : ZMod 16) ≠ 0 := by
  change (Padic.valuation (256 : ℚ_[2]) : ZMod 16) = 8 ∧ _
  rw [show (256 : ℚ_[2]) = 16 ^ 2 by norm_num, Padic.valuation_pow, dyadic_valuation]
  decide +kernel

theorem ur_twist_forbidden (hd : 0 < d) (χ : LocalChar ℚ_[2] (8 * d))
    (h : χ.value (16 ^ d) = 0) (u : ZMod (8 * d)) (hu : Odd u.val) :
    χ.value 2 ≠ u := by
  intro he
  have hh := (compatible_iff hd χ).mp h
  rw [he] at hh
  exact (Nat.not_even_iff_odd.mpr hu) hh

theorem no_global_eight {ι : Type*} [Fintype ι] (p : ι → ℕ) [hp : ∀ i, Fact (p i).Prime]
    (ho : ∀ i, p i ≠ 2) (χ : LocalChar ℚ_[2] 8) (ρ : LocalChar ℝ 8)
    (ψ : ∀ i, LocalChar ℚ_[p i] 8)
    (principal : χ.value 16 + ρ.value 16 + ∑ i, (ψ i).value 16 = 0) :
    χ ≠ unramified 8 := by
  rintro rfl
  have h := reciprocity (d := 1) p ho (unramified 8) ρ ψ (by simpa using principal)
  rw [pow_one, ur_eight.1] at h
  exact ur_eight.2 h

/-- Every old odd-prime unit character has an even value at 2. -/
theorem odd_unit_parity (hd : 0 < d) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (χ : LocalChar ℚ_[p] (8 * d)) : Even (χ.value 2).val := by
  have h := odd_place_kills χ (odd_local p hp)
  rw [show (16 : ℚ_[p]) = 2 ^ 4 by norm_num, ← pow_mul,
    char_power χ (by norm_num : (2 : ℚ_[p]) ≠ 0), half_turn hd] at h
  exact h

/-- Residual equations for one new tame prime. The index none denotes 2,
and the other coordinates are the prescribed odd uniformizers. -/
def Rows {k : ℕ} (old target correction : Option (Fin k) → ZMod m) : Prop :=
  ∀ i, target i + old i + correction i = 0

theorem correction_iff {k : ℕ} (hd : 0 < d)
    (old target : Option (Fin k) → ZMod (8 * d)) (ho : Even (old none).val) :
    (∃ row, Rows old target row ∧ Even (row none).val) ↔ Even (target none).val := by
  rw [← half_turn hd] at ho ⊢
  constructor
  · rintro ⟨row, hrow, he⟩
    rw [← half_turn hd] at he
    have h := congrArg ((↑(4 * d : ℕ) : ZMod (8 * d)) * ·) (hrow none)
    simpa only [mul_add, ho, he, mul_zero, add_zero] using h
  · intro h
    refine ⟨fun i => -(target i + old i), fun i => add_neg_cancel _, ?_⟩
    rw [← half_turn hd, mul_neg, mul_add, h, ho, add_zero, neg_zero]

end GaloisEmbeddingAndMassey.Wang

