import ZariskiCancellationCharZeroDimThree.ZczRThreefold
import ZariskiCancellationCharZeroDimThree.ZczKEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A R : Type} [CommRing k] [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]

/-- Every derivation sends a higher power to a function vanishing at
every zero of its base. -/
theorem res_power_critical (D : Derivation k A A) (f : A →ₐ[k] R)
    {a : A} (ha : f a = 0) {n : ℕ} (hn : 1 < n) : f (D (a ^ n)) = 0 := by
  rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow,
    ha, zero_pow (by omega : n - 1 ≠ 0), zero_mul, mul_zero]

theorem res_no_slice [Nontrivial R] (D : Derivation k A A) (f : A →ₐ[k] R)
    {x y z t : A} {m a b : ℕ} (hm : 0 < m) (ha : 1 < a) (hb : 1 < b)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) (ht : f t = 0)
    (h : x ^ m * y + z ^ a + t ^ b + x = 0) : D x ≠ 1 := by
  intro he
  have hh := congrArg f (congrArg D h)
  simp only [map_add, D.leibniz, smul_eq_mul, map_mul, map_pow, hx, hy,
    zero_pow hm.ne', zero_mul, res_power_critical D f hz ha, res_power_critical D f ht hb,
    he, map_one, map_zero, zero_add] at hh
  exact one_ne_zero hh

/-- This obstruction applies to any algebra containing a Koras–Russell
relation and a point above the origin, including every polynomial
extension. A coordinate may always be differentiated to one. -/
theorem res_coordinate_critical [Nontrivial R] {σ : Type} (f : A →ₐ[k] R)
    {x y z t : A} {m a b : ℕ} (hm : 0 < m) (ha : 1 < a) (hb : 1 < b)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) (ht : f t = 0)
    (h : x ^ m * y + z ^ a + t ^ b + x = 0)
    (e : A ≃ₐ[k] MvPolynomial σ k) (i : σ) : e x ≠ MvPolynomial.X i := by
  intro he
  apply res_no_slice (pushLnd e.symm (MvPolynomial.pderiv i)) f hm ha hb hx hy hz ht h
  rw [pushLnd_apply, AlgEquiv.symm_symm, he, MvPolynomial.pderiv_X_self, map_one]

theorem res_no_cusp_coordinate [Nontrivial k] {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    ¬ IsPlaneCoordinate ((MvPolynomial.X 0) ^ a + (MvPolynomial.X 1) ^ b :
      MvPolynomial (Fin 2) k) := by
  rintro ⟨e, he⟩
  let D := pushLnd e.symm (MvPolynomial.pderiv (0 : Fin 2))
  let f : MvPolynomial (Fin 2) k →ₐ[k] k := MvPolynomial.aeval (fun _ => 0)
  have hD : D ((MvPolynomial.X 0) ^ a + (MvPolynomial.X 1) ^ b) = 1 := by
    unfold D
    rw [pushLnd_apply, AlgEquiv.symm_symm, he, MvPolynomial.pderiv_X_self, map_one]
  have hh := congrArg f hD
  rw [map_add, map_add, res_power_critical D f (MvPolynomial.aeval_X _ 0) ha,
    res_power_critical D f (MvPolynomial.aeval_X _ 1) hb, add_zero, map_one] at hh
  exact zero_ne_one hh

end ZariskiCancellationCharZeroDimThree
