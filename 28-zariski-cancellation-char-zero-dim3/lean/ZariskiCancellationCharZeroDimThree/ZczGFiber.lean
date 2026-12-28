import ZariskiCancellationCharZeroDimThree.ZczGPaths
import ZariskiCancellationCharZeroDimThree.ZczGRigidCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- A polynomial path contained in the fiber must preserve its t-coordinate. -/
theorem gupta_path_constant (f : A →ₐ[k] Polynomial k) (p q : A →ₐ[k] k)
    (h0 : ∀ a, Polynomial.aeval (0 : k) (f a) = p a)
    (h1 : ∀ a, Polynomial.aeval (1 : k) (f a) = q a)
    {z t : A} {n m : ℕ} (h : f (z ^ (n + 2) + t + t ^ (m + 2)) = 0) :
    p t = q t := by
  rw [map_add, map_add, map_pow, map_pow] at h
  have hd := gupta_char_zero_rigidity n m (f z) (f t) h
  rw [← h0, ← h1, Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.aeval_C,
    Polynomial.aeval_C]

/-- Any polynomial chart preserving x would connect the entire x = 0 fiber by
polynomial paths. Distinct t-values on that fiber obstruct such a chart. -/
theorem gupta_fiber_obstruction (e : A ≃ₐ[k] MvPolynomial σ k) (p q : A →ₐ[k] k)
    {x y z t : A} {n m d : ℕ} (hd : 0 < d)
    (he : x ^ d * y = z ^ (n + 2) + t + t ^ (m + 2))
    (hp : p x = 0) (hq : q x = 0) (ht : p t ≠ q t) (i : σ) : e x ≠ MvPolynomial.X i := by
  intro hx
  obtain ⟨f, h0, h1, hf⟩ := gupta_chart_path e p q
  apply ht
  apply gupta_path_constant f p q h0 h1 (z := z) (n := n) (m := m)
  rw [← he, map_mul, map_pow, hf x i hx hp hq, zero_pow hd.ne', zero_mul]

end ZariskiCancellationCharZeroDimThree
