import ZariskiCancellationCharZeroDimThree.ZczQCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k : Type} [Field k]
variable {φ : A k →ₐ[k] Polynomial (A k)} {N e r s : ℕ} {a : A k}

theorem curve_formula (φ : A k →ₐ[k] Polynomial (A k)) (ha : Track N r s a)
    (e : ℕ) (u : kˣ) (i : ℕ) :
    sc u ^ r * (curve φ N e u a).coeff i =
      sc u ^ (s+e*i) * scale (u^N) ((φ a).coeff i) := by
  let g := expPoint φ (Polynomial.CAlgHom.comp (scale (u^N)))
    (Polynomial.C (algebraMap k (A k) ((u:k)^e)) * Polynomial.X)
  have hs (n : ℕ) : g (sc u^n) = Polynomial.C (sc u^n) := by
    rw [map_pow, show g (sc u) = Polynomial.C (sc u) from g.commutes (u:k), map_pow]
  have ht := congrArg g (ha u)
  rw [map_mul, map_mul, hs, hs] at ht
  change sc u ^ r * (g (scale (u^N)⁻¹ a)).coeff i = _
  rw [← Polynomial.coeff_C_mul, ht, Polynomial.coeff_C_mul, show g a = _ from
    expPoint_substitution φ (scale (u^N))
      (Polynomial.C (algebraMap k (A k) ((u:k)^e)) * Polynomial.X) a,
    coeff_scaled, Polynomial.coeff_map, map_pow, pow_add, pow_mul, mul_assoc]
  rfl

theorem curve_bound (φ : A k →ₐ[k] Polynomial (A k)) (ha : Track N r s a)
    (e : ℕ) (u : kˣ) (i : ℕ) (hi : (φ a).natDegree < i) :
    (curve φ N e u a).coeff i = 0 := by
  apply ((Danielewski.scalar_unit (A k) u).pow r).mul_right_inj.mp
  rw [mul_zero, curve_formula φ ha, Polynomial.coeff_eq_zero_of_natDegree_lt hi,
    map_zero, mul_zero]

end

end ZariskiCancellationCharZeroDimThree.Asanuma
