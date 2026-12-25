import EisensteinInt
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Prime.Int

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Eisenstein

open QuadraticAlgebra

def rho : IntRing := ⟨1, -1⟩

def linear (x y : ℤ) : IntRing := ⟨x, -y⟩

def quad (x y : ℤ) : ℤ := x ^ 2 + x * y + y ^ 2

theorem norm_linear (x y : ℤ) : (linear x y).norm = quad x y := by
  rw [norm_formula]; simp [linear, quad]

theorem trace_linear (x y : ℤ) : linear x y + star (linear x y) = ↑(2 * x + y) := by
  ext <;> simp [linear]; ring

theorem linear_ne_zero {x y : ℤ} (h : IsCoprime x y) : linear x y ≠ 0 := by
  intro he
  have hx := congrArg QuadraticAlgebra.re he
  have hy := congrArg QuadraticAlgebra.im he
  simp [linear] at hx hy
  exact not_isCoprime_zero_zero (hx ▸ hy ▸ h)

theorem ramification : rho = 1 - (⟨0, 1⟩ : IntRing) ∧ rho.norm = 3 ∧
    (3 : IntRing) = (⟨1, 1⟩ : IntRing) * rho ^ 2 := by
  decide

theorem three_dvd_iff (x y : ℤ) : 3 ∣ quad x y ↔ 3 ∣ x - y := by
  rw [← Int.prime_three.dvd_pow_iff_dvd (a := x - y) (by decide : 2 ≠ 0),
    show quad x y = (x - y) ^ 2 + 3 * (x * y) by unfold quad; ring]
  exact dvd_add_left (dvd_mul_right (3 : ℤ) (x * y))

theorem rho_dvd_iff (a : IntRing) : rho ∣ a ↔ 3 ∣ a.norm := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [map_mul, ramification.2.1]
    exact dvd_mul_right _ _
  · intro h
    have he : 3 ∣ quad a.re (-a.im) := by
      rw [← norm_linear, show linear a.re (-a.im) = a by simp [linear]]
      exact h
    obtain ⟨u, hu⟩ := (three_dvd_iff _ _).mp he
    refine ⟨⟨a.re - u, u⟩, ?_⟩
    ext <;> simp [rho]; omega

theorem quad_coprime {x y : ℤ} (h : IsCoprime x y) : IsCoprime (quad x y) y := by
  rw [show quad x y = x ^ 2 + y * (x + y) by unfold quad; ring]
  exact h.pow_left.add_mul_left_left _

/-- The 3-adic valuation of the primitive norm is zero or one, including x = y. -/
theorem remove_three {x y : ℤ} (h : IsCoprime x y) :
    ∃ δ n : ℕ, δ ≤ 1 ∧ quad x y = (3 : ℤ) ^ δ * n ∧ IsCoprime (n : ℤ) 3 := by
  have hp := norm_pos (linear_ne_zero h)
  rw [norm_linear] at hp
  by_cases hd : 3 ∣ quad x y
  · have hy := ((quad_coprime h).of_isCoprime_of_dvd_left hd).symm
    obtain ⟨r, hr⟩ := (three_dvd_iff _ _).mp hd
    have hx : x = y + 3 * r := by omega
    let n := y ^ 2 + 3 * (r * y + r ^ 2)
    have hn : quad x y = 3 * n := by rw [hx]; unfold quad n; ring
    have ht : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
    refine ⟨1, n.natAbs, le_rfl, by rw [pow_one, ht, hn], ?_⟩
    rw [ht]
    exact hy.pow_left.add_mul_left_left _
  · refine ⟨0, (quad x y).natAbs, by decide, ?_, ?_⟩
    · rw [pow_zero, one_mul, Int.natAbs_of_nonneg hp.le]
    rw [Int.natAbs_of_nonneg hp.le]
    exact (Int.prime_three.irreducible.coprime_iff_not_dvd.mpr hd).symm

/-- After removing 3, the norm is coprime both to the linear difference
and to the trace. This supplies the two different coprimalities used below. -/
theorem coprime_pair {x y n t : ℤ} (h : IsCoprime x y)
    (hn : quad x y = t * n) (hc : IsCoprime n 3) :
    IsCoprime n (x - y) ∧ IsCoprime n (2 * x + y) := by
  have hy : IsCoprime n y := (quad_coprime h).of_isCoprime_of_dvd_left ⟨t, hn.trans (mul_comm _ _)⟩
  have hz : IsCoprime n (3 * y ^ 2) := hc.mul_right hy.pow_right
  constructor
  · have he : 3 * y ^ 2 = (x - y) * (-(x + 2 * y)) + t * n := by
      rw [← hn]; unfold quad; ring
    rw [he] at hz
    exact hz.of_add_mul_right_right.of_mul_right_left
  · have he : 3 * y ^ 2 = (2 * x + y) * (-(2 * x + y)) + (4 * t) * n := by
      rw [mul_assoc 4, ← hn]; unfold quad; ring
    rw [he] at hz
    exact hz.of_add_mul_right_right.of_mul_right_left

theorem split_multiplier {n d m z k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (hnd : n.Coprime d)
    (he : n * d = m * z ^ k) :
    ∃ a b w t : ℕ, m = a * b ∧ a.Coprime b ∧ n = a * w ^ k ∧ d = b * t ^ k ∧
      z = w * t ∧ (a * w).Coprime (b * t) := by
  obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul (show m ∣ n * d from ⟨_,he⟩)
  have hc := (hnd.of_dvd_left ha).of_dvd_right hb
  obtain ⟨v,hv⟩ := ha
  obtain ⟨u,hu⟩ := hb
  have hprod : v * u = z ^ k := by
    apply mul_left_cancel₀ hm
    rw [← he, hv, hu, hab]
    ring
  have hcop : v.Coprime u :=
    (hnd.of_dvd_left (show v ∣ n from ⟨a, hv.trans (mul_comm _ _)⟩)).of_dvd_right
      ⟨b, hu.trans (mul_comm _ _)⟩
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hcop)) hprod
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr (Nat.coprime_iff_isRelPrime.mp hcop.symm))
    ((mul_comm _ _).trans hprod)
  have hn : n = a * w ^ k := hv.trans (congrArg _ hw)
  have hd : d = b * t ^ k := hu.trans (congrArg _ ht)
  refine ⟨a, b, w, t, hab, hc, hn, hd, (Nat.pow_left_inj hk).mp ?_, ?_⟩
  · rw [mul_pow, ← hw, ← ht, hprod]
  · rw [hn, hd] at hnd
    exact (hnd.of_dvd_left (mul_dvd_mul_left _ (dvd_pow_self w hk))).of_dvd_right
      (mul_dvd_mul_left _ (dvd_pow_self t hk))

theorem split_norm {x y : ℤ} {m z k : ℕ} (hxy : IsCoprime x y) (hm : m ≠ 0) (hk : k ≠ 0)
    (he : (x ^ 3 - y ^ 3).natAbs = m * z ^ k) :
    ∃ δ a b w t : ℕ, δ ≤ 1 ∧ m = a * b ∧ a.Coprime b ∧ (a * w).Coprime 3 ∧
      quad x y = ↑(3 ^ δ * a : ℕ) * (w : ℤ) ^ k ∧ IsCoprime (w : ℤ) (2 * x + y) ∧
      (x - y).natAbs * 3 ^ δ = b * t ^ k ∧ z = w * t ∧ (a * w).Coprime (b * t) := by
  obtain ⟨δ, n, hδ, hn, hc⟩ := remove_three hxy
  obtain ⟨hd, ht⟩ := coprime_pair hxy hn hc
  have hd' : n.Coprime ((x - y).natAbs * 3 ^ δ) := by
    apply Nat.Coprime.mul_right
    · rw [Int.isCoprime_iff_gcd_eq_one] at hd
      exact hd
    · exact Nat.Coprime.pow_right _ (by exact_mod_cast hc : n.Coprime 3)
  have he' : n * ((x - y).natAbs * 3 ^ δ) = m * z ^ k := by
    rw [← he, show x ^ 3 - y ^ 3 = (x - y) * quad x y by unfold quad; ring, hn,
      Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    change n * ((x - y).natAbs * 3 ^ δ) = (x - y).natAbs * (3 ^ δ * n)
    ring
  obtain ⟨a, b, w, t, hab, hcop, hw, hres⟩ := split_multiplier hm hk hd' he'
  have haw : a * w ∣ n := by rw [hw]; exact mul_dvd_mul_left _ (dvd_pow_self _ hk)
  have hw' : w ∣ n := (dvd_mul_left _ _).trans haw
  have hn3 : n.Coprime 3 := by exact_mod_cast hc
  refine ⟨δ, a, b, w, t, hδ, hab, hcop, hn3.of_dvd_left haw, ?_, ?_, hres⟩
  · rw [hn, hw]
    push_cast
    ring
  · exact ht.of_isCoprime_of_dvd_left (by exact_mod_cast hw')

theorem extract_rho {a : IntRing} {δ : ℕ} {m : ℤ} (hδ : δ ≤ 1)
    (he : a.norm = 3 ^ δ * m) : ∃ p : IntRing, a = rho ^ δ * p ∧ p.norm = m := by
  interval_cases δ
  · exact ⟨a, by simp, by simpa using he⟩
  · rw [pow_one] at he
    obtain ⟨p, rfl⟩ := (rho_dvd_iff a).mpr ⟨_, he⟩
    rw [map_mul, ramification.2.1] at he
    exact ⟨p, by rw [pow_one], by omega⟩

/-- The primitive norm gives a unitary divisor a of the multiplier m.
All rotations of the two remaining factors are normalized simultaneously. -/
theorem factorization {x y : ℤ} {m z k : ℕ} (hxy : IsCoprime x y) (hm : m ≠ 0) (hk : k ≠ 0)
    (he : (x ^ 3 - y ^ 3).natAbs = m * z ^ k) :
    ∃ (δ b : ℕ) (ε p v : IntRing), δ ≤ 1 ∧ Six ε ∧ Sector p ∧ Sector v ∧
      linear x y = ε * rho ^ δ * p * v ^ k ∧
      IsCoprime p.re p.im ∧ IsCoprime v.re v.im ∧
      m = p.norm.natAbs * b ∧ p.norm.natAbs.Coprime b ∧
      (p.norm.natAbs * v.norm.natAbs).Coprime 3 ∧
      ∃ t : ℕ, (x - y).natAbs * 3 ^ δ = b * t ^ k ∧ z = v.norm.natAbs * t ∧
        (p.norm.natAbs * v.norm.natAbs).Coprime (b * t) := by
  obtain ⟨δ, a, b, w, t, hδ, hab, hc, h₃, hn, ht, hres⟩ := split_norm hxy hm hk he
  have hw : w ≠ 0 := by
    intro hw
    have hp := norm_pos (linear_ne_zero hxy)
    rw [norm_linear, hn, hw, Nat.cast_zero, zero_pow hk, mul_zero] at hp
    exact lt_irrefl _ hp
  have ht' : IsCoprime (w : IntRing) (linear x y + star (linear x y)) := by
    rw [trace_linear]
    simpa only [Int.cast_natCast] using (ht.intCast (R := IntRing))
  obtain ⟨α, β, hu, hα, hβ⟩ := power_factor hk ((norm_linear x y).trans hn) ht'.isRelPrime hw
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hα
  obtain ⟨π, hπ, hnπ⟩ := extract_rho hδ hα
  have ha : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hm)
  obtain ⟨e, p, hep, hp, heπ⟩ := rotate (a := π) (by
    intro h
    rw [h, norm_zero] at hnπ
    exact ha (by omega))
  obtain ⟨f, v, hfv, hv, hfβ⟩ := rotate (a := β) (by
    intro h
    rw [h, norm_zero] at hβ
    exact hw (by omega))
  have np : p.norm = a := by rw [heπ, map_mul, six_iff.mp hep, one_mul] at hnπ; exact hnπ
  have nv : v.norm = w := by rw [hfβ, map_mul, six_iff.mp hfv, one_mul] at hβ; exact hβ
  have hfac : linear x y = (e * f ^ k) * rho ^ δ * p * v ^ k := by
    rw [hu, hπ, heπ, hfβ, mul_pow]; ring
  have hprim : IsCoprime (linear x y).re (linear x y).im := hxy.neg_right
  refine ⟨δ, b, e * f ^ k, p, v, hδ, ?_, hp, hv, hfac,
    primitive_factor hprim (by rw [hfac]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    primitive_factor hprim (by rw [hfac]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hk) _),
    ?_, ?_, ?_, ⟨t, ?_⟩⟩
  · rw [six_iff, map_mul, map_pow, six_iff.mp hep, six_iff.mp hfv, one_pow, one_mul]
  · simpa [np] using hab
  · simpa [np] using hc
  · simpa [np, nv] using h₃
  · simpa [np, nv] using hres

/-- The remaining scalar equation and the Eisenstein identity suffice for
reconstruction. This direction needs neither primality nor coprimality. -/
theorem reconstruct {x y : ℤ} {δ k b t : ℕ} {ε p v : IntRing}
    (hu : Six ε) (he : linear x y = ε * rho ^ δ * p * v ^ k)
    (hd : (x - y).natAbs * 3 ^ δ = b * t ^ k) :
    (x ^ 3 - y ^ 3).natAbs = (p.norm.natAbs * b) * (v.norm.natAbs * t) ^ k := by
  rw [show x ^ 3 - y ^ 3 = (x - y) * quad x y by unfold quad; ring, ← norm_linear, he,
    map_mul, map_mul, map_mul, map_pow, map_pow, six_iff.mp hu, ramification.2.1, one_mul]
  simp only [Int.natAbs_mul, Int.natAbs_pow, show (3 : ℤ).natAbs = 3 by rfl]
  rw [← mul_assoc, ← mul_assoc, hd, mul_pow]
  ring

#print axioms norm_linear
#print axioms trace_linear
#print axioms linear_ne_zero
#print axioms ramification
#print axioms three_dvd_iff
#print axioms rho_dvd_iff
#print axioms quad_coprime
#print axioms remove_three
#print axioms coprime_pair
#print axioms split_multiplier
#print axioms split_norm
#print axioms extract_rho
#print axioms factorization
#print axioms reconstruct
end Eisenstein
