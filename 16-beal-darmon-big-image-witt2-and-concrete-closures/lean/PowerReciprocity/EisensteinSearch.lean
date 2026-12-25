import EisensteinDescent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Eisenstein
open QuadraticAlgebra

/-- No rational prime congruent to 2 modulo 3 occurs in a primitive norm. -/
theorem inert {p : ℕ} (hp : p.Prime) (hc : p % 3 = 2) {u : IntRing}
    (h : IsCoprime u.re u.im) : ¬p ∣ u.norm.natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [← Int.cast_natCast, norm_abs, norm_formula] at he
  push_cast at he
  have hi : (u.im : ZMod p) ≠ 0 := by
    intro hi
    rw [hi, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    have hb := h.intCast (R := ZMod p)
    rw [hi, sq_eq_zero_iff.mp he] at hb
    exact not_isCoprime_zero_zero hb
  let t := -(u.re : ZMod p) / u.im
  have ht : t ^ 2 + t + 1 = 0 := by
    dsimp [t]
    field_simp
    linear_combination he
  have ht' : t ^ 3 = 1 := by linear_combination (t - 1) * ht
  have hpow : t ^ 2 = t := by
    have hq : p = 3 * (p / 3) + 2 := by omega
    calc
      t ^ 2 = t ^ (3 * (p / 3) + 2) := by rw [pow_add, pow_mul, ht', one_pow, one_mul]
      _ = t ^ p := by rw [← hq]
      _ = t := ZMod.pow_card _
  have h1 : t = 1 := by rwa [pow_succ, hpow, ← sq, hpow] at ht'
  rw [h1] at ht
  have h3 : (↑(3 : ℕ) : ZMod p) = 0 := by simpa using (show (3 : ZMod p) = 0 by
    linear_combination ht)
  have eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h3)
  omega

theorem prime_of_norm {u : IntRing} {p : ℕ} (hp : p.Prime) (h : u.norm = p) : Prime u := by
  apply irreducible_iff_prime.mp
  refine ⟨fun hu => hp.ne_one (by exact_mod_cast h.symm.trans (unit_iff.mp hu)), ?_⟩
  intro x y he
  rw [he, map_mul] at h
  have h' := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h'
  have hu := hp.prime.irreducible.isUnit_or_isUnit h'.symm
  rw [unit_iff, unit_iff]
  simpa only [Nat.isUnit_iff, ← Int.isUnit_iff_natAbs_eq, ← isUnit_iff_norm_isUnit,
    unit_iff] using hu

/-- A split prime power is taken on exactly one side, even when the
cofactor t itself shares the rational prime p. -/
theorem split_power {u π : IntRing} {p a : ℕ} {t : ℤ}
    (hu : IsCoprime u.re u.im) (hp : p.Prime) (hπ : π.norm = p)
    (hcop : IsCoprime π (star π)) (he : u.norm = t * (p : ℤ) ^ a) :
    ∃ v : IntRing, v.norm = t ∧ (u = v * π ^ a ∨ u = v * (star π) ^ a) := by
  have hprime := prime_of_norm hp hπ
  have hfac : (p : IntRing) = π * star π := by rw [← norm_mul_star, hπ, Int.cast_natCast]
  have hd : π ^ a ∣ u * star u := by
    rw [← norm_mul_star, he, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hfac, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hf {s : IntRing} (hs : s.norm = p) (h : s ^ a ∣ u) :
      ∃ v : IntRing, v.norm = t ∧ u = v * s ^ a := by
    obtain ⟨v, hv⟩ := h
    refine ⟨v, ?_, hv.trans (mul_comm _ _)⟩
    rw [hv, map_mul, map_pow, hs, mul_comm] at he
    exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) he
  by_cases h : π ∣ u
  · have hnot : ¬π ∣ star u := by
      rintro ⟨w, hw⟩
      have hs : star π ∣ u := ⟨star w, by simpa [star_mul, mul_comm] using congrArg star hw⟩
      have hd' : (algebraMap ℤ IntRing (p : ℤ)) ∣ u := by
        change (p : IntRing) ∣ u
        rw [hfac]
        exact hcop.mul_dvd h hs
      obtain ⟨hr, hi⟩ := algebraMap_dvd_iff.mp hd'
      exact hp.ne_one (Int.isUnit_iff_natAbs_eq.mp (hu.isUnit_of_dvd' hr hi))
    obtain ⟨v, hv, heq⟩ := hf hπ (hprime.pow_dvd_of_dvd_mul_right a hnot hd)
    exact ⟨v, hv, Or.inl heq⟩
  · obtain ⟨w, hw⟩ := hprime.pow_dvd_of_dvd_mul_left a h hd
    have h' : (star π) ^ a ∣ u := ⟨star w, by
      simpa [star_mul, star_pow, mul_comm] using congrArg star hw⟩
    obtain ⟨v, hv, heq⟩ := hf ((norm_star π).trans hπ) h'
    exact ⟨v, hv, Or.inr heq⟩

theorem split_examples :
    let x : IntRing := ⟨3, 1⟩
    let y : IntRing := ⟨4, 1⟩
    let z : IntRing := ⟨5, 2⟩
    x.norm = 7 ∧ IsCoprime x (star x) ∧
    y.norm = 13 ∧ IsCoprime y (star y) ∧
    z.norm = 19 ∧ IsCoprime z (star z) := by
  exact ⟨rfl, ⟨⟨1,1⟩, ⟨0,-1⟩, by decide⟩, rfl, ⟨⟨-1,1⟩, ⟨2,0⟩, by decide⟩,
    rfl, ⟨⟨1,1⟩, ⟨0,-1⟩, by decide⟩⟩

theorem norm_power_bound {x y : ℤ} {Q : ℕ} (hx : x.natAbs ^ 3 ≤ Q) (hy : y.natAbs ^ 3 ≤ Q) :
    (quad x y : ℝ) ≤ 3 * (Q : ℝ) ^ ((2 : ℝ) / 3) := by
  let R := max x.natAbs y.natAbs
  have hR : R ^ 3 ≤ Q := by
    rcases le_total x.natAbs y.natAbs with h | h
    · simpa [R, max_eq_right h] using hy
    · simpa [R, max_eq_left h] using hx
  have hx' : x ^ 2 ≤ (R : ℤ) ^ 2 := by
    rw [← sq_abs, ← Int.natCast_natAbs]
    exact_mod_cast Nat.pow_le_pow_left (le_max_left x.natAbs y.natAbs) 2
  have hy' : y ^ 2 ≤ (R : ℤ) ^ 2 := by
    rw [← sq_abs, ← Int.natCast_natAbs]
    exact_mod_cast Nat.pow_le_pow_left (le_max_right x.natAbs y.natAbs) 2
  have hq : quad x y ≤ 3 * (R : ℤ) ^ 2 := by
    unfold quad
    linarith only [hx', hy', sq_nonneg (x - y)]
  have hreal : (R : ℝ) ^ 2 ≤ (Q : ℝ) ^ ((2 : ℝ) / 3) := by
    have hreal := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 3)
      (by exact_mod_cast hR : (R : ℝ) ^ 3 ≤ (Q : ℝ)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(3 : ℕ) : ℝ) * (2 / 3) = ↑(2 : ℕ)
        by norm_num, Real.rpow_natCast] at hreal
    exact hreal
  exact le_trans (by exact_mod_cast hq : (quad x y : ℝ) ≤ 3 * (R : ℝ) ^ 2)
    (mul_le_mul_of_nonneg_left hreal (by norm_num))

theorem exact_bound {x y : ℤ} {δ k Q : ℕ} {ε π v : IntRing}
    (hu : Six ε) (he : linear x y = ε * rho ^ δ * π * v ^ k)
    (hx : x.natAbs ^ 3 ≤ Q) (hy : y.natAbs ^ 3 ≤ Q) :
    (3 : ℝ) ^ δ * (π.norm : ℝ) * ((v.re : ℝ) ^ 2 - v.re * (v.im : ℝ) + v.im ^ 2) ^ k ≤
      3 * (Q : ℝ) ^ ((2 : ℝ) / 3) := by
  have hn := norm_power_bound hx hy
  rw [← norm_linear, he, map_mul, map_mul, map_mul, map_pow, map_pow, six_iff.mp hu,
    ramification.2.1, one_mul, norm_formula v] at hn
  push_cast at hn
  exact hn

/-- Arbitrary positive multiplier, signed inputs and signed z. The two
half-open sectors and the exact power bound give a finite search for fixed k. -/
theorem search {x y z : ℤ} {m k Q : ℕ} (hxy : IsCoprime x y) (hm : 0 < m) (hk : 6 ≤ k)
    (he : |x ^ 3 - y ^ 3| = (m : ℤ) * z ^ k)
    (hx : |x| ^ 3 ≤ (Q : ℤ)) (hy : |y| ^ 3 ≤ (Q : ℤ)) :
    ∃ (δ b : ℕ) (ε π v : IntRing), δ ≤ 1 ∧ Six ε ∧ Sector π ∧ Sector v ∧
      linear x y = ε * rho ^ δ * π * v ^ k ∧
      IsCoprime π.re π.im ∧ IsCoprime v.re v.im ∧
      m = π.norm.natAbs * b ∧ π.norm.natAbs.Coprime b ∧
      (π.norm.natAbs * v.norm.natAbs).Coprime 3 ∧
      (∃ t : ℕ, (x - y).natAbs * 3 ^ δ = b * t ^ k ∧ z.natAbs = v.norm.natAbs * t ∧
        (π.norm.natAbs * v.norm.natAbs).Coprime (b * t)) ∧
      π.re ^ 2 ≤ 2 * π.norm ∧ v.re ^ 2 ≤ 2 * v.norm ∧
      (3 : ℝ) ^ δ * (π.norm : ℝ) * ((v.re : ℝ) ^ 2 - v.re * (v.im : ℝ) + v.im ^ 2) ^ k ≤
        3 * (Q : ℝ) ^ ((2 : ℝ) / 3) := by
  have he' := congrArg Int.natAbs he
  rw [Int.natAbs_abs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at he'
  obtain ⟨δ, b, ε, π, v, hδ, hu, hp, hv, hf, hπ, hw, ha, hc, h3, hres⟩ :=
    factorization hxy hm.ne' (by omega : k ≠ 0) he'
  rw [← Int.natCast_natAbs] at hx hy
  refine ⟨δ, b, ε, π, v, hδ, hu, hp, hv, hf, hπ, hw, ha, hc, h3, hres,
    ?_, ?_, exact_bound hu hf (by exact_mod_cast hx) (by exact_mod_cast hy)⟩
  · linarith only [coord_bound π, sq_nonneg π.im]
  · linarith only [coord_bound v, sq_nonneg v.im]

/-- The permitted multiplier factors for the single-prime searches. -/
def Listed (m : ℕ) (π : IntRing) : Prop :=
  π = 1 ∨ (m = 7 ∧ (π = ⟨3,1⟩ ∨ π = ⟨2,-1⟩)) ∨
    (m = 13 ∧ (π = ⟨4,1⟩ ∨ π = ⟨3,-1⟩)) ∨ (m = 19 ∧ (π = ⟨5,2⟩ ∨ π = ⟨3,-2⟩))

theorem matches_prime {m : ℕ} {u : IntRing}
    (hm : m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨ m = 19)
    (h : IsCoprime u.re u.im) (hn : u.norm.natAbs ∣ m) :
    ∃ e p : IntRing, Six e ∧ Listed m p ∧ u = e * p := by
  have hp : m.Prime := by rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  rcases (Nat.dvd_prime hp).mp hn with h₁ | h₂
  · exact ⟨u, 1, six_iff.mpr (by have := norm_abs u; omega), Or.inl rfl, (mul_one _).symm⟩
  have yes {π : IntRing} (hπ : π.norm = m) (hc : IsCoprime π (star π))
      (hl : Listed m π) (hs : Listed m (star π)) :
      ∃ e p : IntRing, Six e ∧ Listed m p ∧ u = e * p := by
    have he : u.norm = 1 * (m : ℤ) ^ 1 := by
      rw [one_mul, pow_one, ← norm_abs u, h₂]
    obtain ⟨v, hv, heq⟩ := split_power h hp hπ hc he
    rcases heq with h | h
    · exact ⟨v, π, six_iff.mpr hv, hl, by simpa using h⟩
    · exact ⟨v, star π, six_iff.mpr hv, hs, by simpa using h⟩
  have no (hc : m % 3 = 2) : False := inert hp hc h (by rw [h₂])
  obtain ⟨h₇, c₇, h₁₃, c₁₃, h₁₉, c₁₉⟩ := split_examples
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact yes h₇ c₇ (by unfold Listed; decide) (by unfold Listed; decide)
  · exact False.elim (no rfl)
  · exact yes h₁₃ c₁₃ (by unfold Listed; decide) (by unfold Listed; decide)
  · exact False.elim (no rfl)
  · exact yes h₁₉ c₁₉ (by unfold Listed; decide) (by unfold Listed; decide)

theorem search_primes {x y z : ℤ} {m k Q : ℕ} (hxy : IsCoprime x y)
    (hm : m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨ m = 19) (hk : 6 ≤ k)
    (he : |x ^ 3 - y ^ 3| = (m : ℤ) * z ^ k)
    (hx : |x| ^ 3 ≤ (Q : ℤ)) (hy : |y| ^ 3 ≤ (Q : ℤ)) :
    ∃ (δ : ℕ) (ε π v : IntRing), δ ≤ 1 ∧ Six ε ∧ Listed m π ∧ Sector v ∧
      linear x y = ε * rho ^ δ * π * v ^ k ∧ v.re ^ 2 ≤ 2 * v.norm ∧
      (3 : ℝ) ^ δ * (π.norm : ℝ) * ((v.re : ℝ) ^ 2 - v.re * (v.im : ℝ) + v.im ^ 2) ^ k ≤
        3 * (Q : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨δ, b, ε, u, v, hδ, hu, _, hv, hf, hprim, _, hm', _, _, _, _, hv', hb⟩ :=
    search hxy (by omega : 0 < m) hk he hx hy
  obtain ⟨e, π, he', hl, heq⟩ := matches_prime hm hprim ⟨b, hm'⟩
  rw [heq] at hf hb
  rw [map_mul, six_iff.mp he', one_mul] at hb
  refine ⟨δ, ε * e, π, v, hδ, ?_, hl, hv, by rw [hf]; ring, hv', hb⟩
  rw [six_iff, map_mul, six_iff.mp hu, six_iff.mp he', mul_one]

#print axioms inert
#print axioms prime_of_norm
#print axioms split_power
#print axioms split_examples
#print axioms norm_power_bound
#print axioms exact_bound
#print axioms search
#print axioms matches_prime
#print axioms search_primes
end Eisenstein
