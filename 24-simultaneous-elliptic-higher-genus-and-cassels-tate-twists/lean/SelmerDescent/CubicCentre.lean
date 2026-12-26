import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.CubicCentre

/-- The two additive relations come from the two different poles.
The second one has been cleared of its denominators. -/
theorem centre {K : Type} [Field K] (a b c d : K)
    (hac : a ≠ c) (had : a ≠ d)
    (hs : a+b=c+d) (hi : (a+b)*(c*d)=(c+d)*(a*b)) :
    a+b=0 ∧ c+d=0 := by
  rw [← hs] at hi
  have z : a+b=0 := by
    by_contra hn
    have e := mul_left_cancel₀ hn hi
    have f : (a-c)*(a-d)=0 := by linear_combination a*hs + e
    exact (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr had)) f
  exact ⟨z,hs.symm.trans z⟩

def test (a b c : Fin 3) (p k : ℕ) : Bool :=
  decide ((2^a.val * 3^b.val * 5^c.val)^k % p = 1)

lemma cube_kernel : ∀ a b c : Fin 3,
    test a b c 7 2 = true → test a b c 13 4 = true →
    test a b c 19 6 = true → a=0 ∧ b=0 ∧ c=0 := by decide

def form (u v : ℤ) := u^2 + u*v + v^2

lemma split (u v : ℤ) : u^3-v^3 = (u-v)*form u v := by
  unfold form
  ring

lemma positive (u v : ℤ) (hu : u ≠ 0) : 0 < form u v := by
  unfold form
  nlinarith [sq_nonneg (u+v),sq_pos_of_ne_zero hu,sq_nonneg v]

/-- If the cyclotomic factor has only small primes, its value is at most
three. Then the linear factor cannot have a large prime divisor. -/
lemma small_linear (u v : ℤ) (h : form u v ≤ 3) : -3 ≤ u-v ∧ u-v ≤ 3 := by
  unfold form at h
  have e : (u-v)^2 ≤ 12 := by nlinarith [sq_nonneg (u+v)]
  constructor <;> nlinarith

lemma small_quadratic (u v : ℤ) (ha : |u| ≤ 128) (hb : |v| ≤ 128) :
    form u v ≤ 49152 := by
  have u2 : u^2 ≤ 128^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have v2 : v^2 ≤ 128^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  unfold form
  nlinarith [sq_nonneg (u-v)]

theorem impossible (u v p : ℤ) (hp : 500000 < p) (hu : u ≠ 0) (hne : u ≠ v)
    (h : p ∣ u^3-v^3) (prime : ∀ x y : ℤ, p ∣ x*y → p ∣ x ∨ p ∣ y)
    (coprime : ¬ p ∣ 3*v^2)
    (linear : ¬ p ∣ u-v → |u| ≤ 128 ∧ |v| ≤ 128)
    (quadratic : ¬ p ∣ form u v → form u v ≤ 3) : False := by
  have n : ¬ p ∣ u-v := by
    intro d
    have z : ¬ p ∣ form u v := by
      intro hd
      have e : p ∣ 3*v^2 := by
        have f : form u v - (u-v)*(u+2*v) = 3*v^2 := by unfold form; ring
        rw [← f]
        exact dvd_sub hd (dvd_mul_of_dvd_left d _)
      exact coprime e
    have b := small_linear _ _ (quadratic z)
    have k := Int.le_of_dvd (show 0 < |u-v| by exact abs_pos.mpr (sub_ne_zero.mpr hne))
      (show p ∣ |u-v| by
        rcases le_total 0 (u-v) with h' | h'
        · rwa [abs_of_nonneg h']
        · rwa [abs_of_nonpos h',dvd_neg])
    have w := abs_le.mpr b
    omega
  rw [split] at h
  have t := (prime _ _ h).resolve_left n
  have k := Int.le_of_dvd (positive _ _ hu) t
  have a := linear n
  have b := small_quadratic u v a.1 a.2
  omega

end SelmerDescent.CubicCentre
