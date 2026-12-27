import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Ternary

/-- A positive definite ternary form in integral coordinates. -/
def L {R : Type*} [CommRing R] (x y z : R) : R :=
  (x + y + z) ^ 2 + (x - y) ^ 2 + 4 * z ^ 2

/-- Its genus companion. -/
def K {R : Type*} [CommRing R] (x y z : R) : R := x ^ 2 + y ^ 2 + 16 * z ^ 2

theorem companion_square {R : Type*} [CommRing R] (m : R) : K m 0 0 = m ^ 2 := by
  unfold K
  ring

theorem positive (x y z : ℤ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < L x y z := by
  unfold L
  by_contra! hn
  have a := sq_nonneg (x+y+z)
  have b := sq_nonneg (x-y)
  have c := sq_nonneg z
  have d : x+y+z = 0 := sq_eq_zero_iff.mp (by linarith)
  have e : x-y = 0 := sq_eq_zero_iff.mp (by linarith)
  have f : z = 0 := sq_eq_zero_iff.mp (by linarith)
  omega

theorem sq_mod_four (a : ℕ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a % 4 <;> decide

theorem sq_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

/-- A factor that is 3 modulo 4 cannot be a sum of two squares.
In a norm product an inert prime must divide both factors. -/
theorem inert_common {a b : ℕ} (ha : a % 4 = 3) (hb : b ≠ 0)
    (h : ∃ u v : ℕ, a * b = u ^ 2 + v ^ 2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ a ∧ p ∣ b := by
  have hn : ¬ ∃ x y : ℕ, a = x^2 + y^2 := by
    rintro ⟨x, y, rfl⟩
    rw [Nat.add_mod] at ha
    have hx := sq_mod_four x
    have hy := sq_mod_four y
    omega
  rw [Nat.eq_sq_add_sq_iff] at hn
  push Not at hn
  obtain ⟨p, hp, hr, he⟩ := hn
  obtain ⟨pr, hd, hne⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨p, pr, hr, hd, ?_⟩
  by_contra hb'
  have hu : p ∈ (a*b).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr, dvd_mul_of_dvd_left hd b, mul_ne_zero hne hb⟩
  have hv := Nat.eq_sq_add_sq_iff.mp h p hu hr
  rw [Nat.padicValNat_def] at he hv
  rw [multiplicity_mul pr.prime (Nat.finiteMultiplicity_iff.mpr ⟨pr.ne_one,
    Nat.pos_of_ne_zero (mul_ne_zero hne hb)⟩), multiplicity_eq_zero_of_not_dvd hb', add_zero] at hv
  exact Nat.not_even_iff_odd.mpr he hv

/-- A square with root 1 modulo 4 can only occur with an inert prime factor.
No primitivity restriction is imposed. -/
theorem inert_of_one {m : ℕ} (hm : m % 4 = 1) {x y z : ℤ}
    (he : L x y z = (m : ℤ)^2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  unfold L at he
  have hz : z % 2 = 1 := by
    have ha := sq_mod_two (x+y+z)
    have hb := sq_mod_two (x-y)
    have hc := sq_mod_two m
    omega
  have hn : 4*z^2 ≤ (m : ℤ)^2 := by
    linarith [sq_nonneg (x+y+z), sq_nonneg (x-y)]
  have h₁ : 0 ≤ (m : ℤ) - 2*z := by
    by_contra! h'
    nlinarith
  have h₂ : 0 ≤ (m : ℤ) + 2*z := by
    by_contra! h'
    nlinarith
  let a := ((m : ℤ) - 2*z).natAbs
  let b := ((m : ℤ) + 2*z).natAbs
  have ha : (a : ℤ) = m - 2*z := Int.natAbs_of_nonneg h₁
  have hb : (b : ℤ) = m + 2*z := Int.natAbs_of_nonneg h₂
  have hf : a * b = (x+y+z).natAbs^2 + (x-y).natAbs^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [ha, hb, sq_abs, sq_abs]
    linarith
  obtain ⟨p, hp, hr, hd, hk⟩ :=
    inert_common (a := a) (b := b) (by omega) (by omega) ⟨_, _, hf⟩
  refine ⟨p, hp, hr, ?_⟩
  have hd' : p ∣ 2*m := by
    rw [show 2*m = a+b by omega]
    exact dvd_add hd hk
  rcases hp.dvd_mul.mp hd' with h|h
  · have : p ≤ 2 := Nat.le_of_dvd (by decide) h
    omega
  · exact h

theorem split_product (ps : List ℕ) (h : ∀ p ∈ ps, p % 4 = 1 ∧ p.Prime) :
    ps.prod % 4 = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ ps.prod → p % 4 = 1 := by
  induction ps with
  | nil =>
    refine ⟨by decide, fun p hp hd ↦ (hp.not_dvd_one hd).elim⟩
  | cons q qs ih =>
    obtain ⟨hq, hq'⟩ := h q (by simp)
    obtain ⟨hqs, hqs'⟩ := ih (fun p hp ↦ h p (List.mem_cons_of_mem _ hp))
    rw [List.prod_cons]
    constructor
    · rw [Nat.mul_mod, hq, hqs]
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with hd|hd
      · rw [(Nat.prime_dvd_prime_iff_eq hp hq').mp hd, hq]
      · exact hqs' p hp hd

theorem split_miss (ps : List ℕ) (h : ∀ p ∈ ps, p % 4 = 1 ∧ p.Prime) :
    ¬ ∃ x y z : ℤ, L x y z = (ps.prod : ℤ)^2 := by
  rintro ⟨x, y, z, he⟩
  obtain ⟨hm, hall⟩ := split_product ps h
  obtain ⟨p, hp, hr, hd⟩ := inert_of_one hm he
  have := hall p hp hd
  omega

theorem sq_mod_four_parity (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [Nat.pow_mod, show a % 2 = a % 4 % 2 by omega]
  have h : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a % 4 <;> decide

theorem three_sum (a b c d : ℕ) (h : (a^2 + b^2 + c^2 + d^2) % 4 = 3) :
    (a*d + b*c) % 2 = 1 := by
  have ha := sq_mod_four_parity a
  have hb := sq_mod_four_parity b
  have hc := sq_mod_four_parity c
  have hd := sq_mod_four_parity d
  have hs : a % 2 + b % 2 + c % 2 + d % 2 = 3 := by omega
  rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod b]
  have h₁ : a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∨
      a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1 ∧ d % 2 = 1 ∨
      a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0 ∧ d % 2 = 1 ∨
      a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 0 := by omega
  rcases h₁ with ⟨ha',hb',hc',hd'⟩|⟨ha',hb',hc',hd'⟩|⟨ha',hb',hc',hd'⟩|⟨ha',hb',hc',hd'⟩ <;>
    rw [ha', hb', hc', hd']

theorem quaternion (a b c d m : ℤ) (h : a^2 + b^2 + c^2 + d^2 = m)
    (hm : m % 4 = 3) (hz : (a*d+b*c) % 2 = 1) :
    ∃ x y z : ℤ, L x y z = m^2 := by
  let u := a^2 + b^2 - c^2 - d^2
  let v := 2*(a*c + b*d)
  let z := a*d - b*c
  have hu : u % 2 = 1 := by unfold u; omega
  have hv : v % 2 = 0 := by unfold v; omega
  have hz' : z % 2 = 1 := by unfold z; omega
  obtain ⟨x, hx⟩ : (2 : ℤ) ∣ u + v - z := by omega
  obtain ⟨y, hy⟩ : (2 : ℤ) ∣ u - v - z := by omega
  refine ⟨x, y, z, ?_⟩
  unfold L
  rw [show x+y+z = u by omega, show x-y = v by omega, ← h]
  unfold u v z
  ring

/-- An unconditional constructive converse, with no threshold. -/
theorem inert_hit {m : ℕ} (hm : m % 4 = 3) :
    ∃ x y z : ℤ, L x y z = (m : ℤ)^2 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares m
  have hz := three_sum a b c d (by rwa [h])
  exact quaternion a b c d m (by exact_mod_cast h) (by omega) (by exact_mod_cast hz)

theorem scale_hit {p m : ℕ} (hd : p ∣ m) (h : ∃ x y z : ℤ, L x y z = (p : ℤ)^2) :
    ∃ x y z : ℤ, L x y z = (m : ℤ)^2 := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨x,y,z,he⟩ := h
  refine ⟨x*k, y*k, z*k, ?_⟩
  rw [Nat.cast_mul, mul_pow, ← he]
  unfold L
  ring

/-- For unrestricted representation the presence of an inert prime matters.
The product character alone cannot distinguish every case. -/
theorem odd_square_iff (m : ℕ) (hm : m % 2 = 1) :
    (∃ x y z : ℤ, L x y z = (m : ℤ)^2) ↔
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  constructor
  · intro h
    by_contra hn
    have h0 : m ≠ 0 := by omega
    have good : ∀ p ∈ m.primeFactorsList, p % 4 = 1 ∧ p.Prime := by
      intro p hp
      obtain ⟨hp',hd⟩ := (Nat.mem_primeFactorsList h0).mp hp
      have ho : p % 2 = 1 := by
        rcases hp'.eq_two_or_odd with he|he
        · subst p; omega
        · exact he
      have : p % 4 ≠ 3 := fun e ↦ hn ⟨p,hp',e,hd⟩
      exact ⟨by omega, hp'⟩
    apply split_miss _ good
    rwa [Nat.prod_primeFactorsList h0]
  · rintro ⟨p, _, hp, hd⟩
    exact scale_hit hd (inert_hit hp)

theorem parity_trap :
    (∃ x y z : ℤ, L x y z = ((3*7 : ℤ))^2) ∧
    ¬ ∃ x y z : ℤ, L x y z = ((5*13 : ℤ))^2 := by
  constructor
  · exact ⟨-7,7,7, by decide +kernel⟩
  · exact split_miss [5,13] (by simp; decide +kernel)

end Ternary
end QuadraticFormsAndSpinorGenera
