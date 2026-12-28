import ZariskiCancellationCharZeroDimThree.ZczEJetAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
  {D : Derivation k A A}

variable {B : Type v} [CommRing B] [Algebra k B]

theorem expPoint_eval_map (φ : A →ₐ[k] Polynomial A) (f : A →ₐ[k] B) (s : B) (a : A) :
    expPoint φ f s a = Polynomial.eval s ((φ a).map f.toRingHom) :=
  Polynomial.eval₂_eq_eval_map _

variable [CharZero k]

theorem integrate_zero (hD : IsLND D) (f : A →ₐ[k] B) :
    expPoint (integrateLND hD) f 0 = f := by
  apply AlgHom.ext
  intro a
  rw [expPoint_eval_map, Polynomial.eval_zero_map, integrated_initial]
  rfl

include k in
theorem polynomial_initial_unique
    {p q : Polynomial B} (hd : p.derivative = q.derivative) (h0 : p.eval 0 = q.eval 0) :
    p = q := by
  apply sub_eq_zero.mp
  have he : (p-q).derivative = 0 := by rw [map_sub, hd, sub_self]
  have hc := lnd_polynomial_constant k B he
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero] at h0
  rw [hc, Polynomial.coeff_sub, h0, sub_self, map_zero]

/-- The translated orbit and the orbit starting from a translated point solve
the same finite differential recurrence with the same initial values. -/
theorem integrate_translation (hD : IsLND D) (f : A →ₐ[k] B) (s : B) (a : A) :
    (integrateLND hD a).map (expPoint (integrateLND hD) f s).toRingHom =
      ((integrateLND hD a).map f.toRingHom).comp (Polynomial.C s + Polynomial.X) := by
  obtain ⟨n, hn⟩ := hD a
  induction n generalizing a with
  | zero =>
    change a = 0 at hn
    subst a
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    apply polynomial_initial_unique (k := k)
    · rw [Polynomial.derivative_map, Polynomial.derivative_comp,
        Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
        zero_add, one_mul, Polynomial.derivative_map, integrated_derivative]
      exact ih _ hn
    · rw [Polynomial.eval_zero_map, integrated_initial, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero]
      exact expPoint_eval_map _ _ _ _

theorem integrate_isExpMap (hD : IsLND D) : IsExpMap (integrateLND hD) := by
  intro R _ _ f
  refine ⟨integrate_zero hD f, ?_⟩
  intro s t
  apply AlgHom.ext
  intro a
  rw [expPoint_eval_map, integrate_translation, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, expPoint_eval_map]

end ZariskiCancellationCharZeroDimThree
