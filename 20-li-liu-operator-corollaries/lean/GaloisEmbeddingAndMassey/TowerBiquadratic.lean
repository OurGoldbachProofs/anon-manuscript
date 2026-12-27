import GaloisEmbeddingAndMassey.TowerThreshold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GaloisEmbeddingAndMassey.Tower


theorem two_norms {p : ℕ} {a b g q : ℤ} (h : (a-b)*g = a^p-b^p) :
    (g+(a-b)*q^p)^2-4*(a*q)^p = (g-(a-b)*q^p)^2-4*(b*q)^p ∧
    (g+(a-b)*q^p)^2-4*(a*q)^p = g^2+(a-b)^2*(q^p)^2-2*(a^p+b^p)*q^p := by
  rw [mul_pow, mul_pow]
  constructor
  · linear_combination 4 * q^p * h
  · linear_combination 2 * q^p * h

theorem negative_discriminant {w a b g x : ℝ} (hw : 0 < w)
    (ha : 16*w^2 ≤ a) (hb : 16*w^2 ≤ b)
    (hg : g^2 ≤ 4*w^2) (hx : x^2 ≤ w^2) :
    g^2 + x^2 - 2*(a+b) < 0 := by
  nlinarith

theorem detect_classes {F : Type} [Field F] {x y s t : F} (hs : s ≠ 0) (ht : t ≠ 0)
    (e : s*x + 0*y = 0) (f : 0*x + t*y = 0) : x = 0 ∧ y = 0 := by
  simpa [hs,ht] using And.intro e f

/-- If all generators are odd, every degree-two commutator is even. -/
theorem degree_two {F V W : Type} [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] (B : V →ₗ[F] V →ₗ[F] W)
    (c : V →ₗ[F] V) (e : W →ₗ[F] W)
    (hc : ∀ v, c v = -v) (he : ∀ v w, e (B v w) = B (c v) (c w))
    (v w : V) : e (B v w) = B v w := by
  simp [he,hc]

theorem weighted_test {r s : ℕ} (hr : r ≤ 5) (hs : s ≤ 1) (h : s ≤ r) :
    1 - 4*(1/2 : ℚ) + s*(1/2 : ℚ)^2 + (r-s : ℕ)*(1/2 : ℚ)^3 ≤ -(1/4 : ℚ) := by
  rw [Nat.cast_sub h]
  have ha : (r : ℚ) ≤ 5 := by exact_mod_cast hr
  have hb : (s : ℚ) ≤ 1 := by exact_mod_cast hs
  linarith

theorem pair_count {m n p : ℕ} (h : 2*p+2 ≤ m) (k : 2*p+2 ≤ n) :
    (p+1)*m + p*n < m*n := by
  have hm : 0 < m := by omega
  nlinarith

end GaloisEmbeddingAndMassey.Tower
