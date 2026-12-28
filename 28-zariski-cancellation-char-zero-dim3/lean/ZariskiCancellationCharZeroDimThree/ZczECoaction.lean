import ZariskiCancellationCharZeroDimThree.ZczETangent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

theorem expPoint_substitution (φ : A →ₐ[k] Polynomial A)
    (f : A →ₐ[k] B) (t : Polynomial B) (a : A) :
    expPoint φ (Polynomial.CAlgHom.comp f) t a = ((φ a).map f.toRingHom).comp t := by
  change (φ a).eval₂ (Polynomial.C.comp f.toRingHom) t =
    ((φ a).map f.toRingHom).eval₂ Polynomial.C t
  rw [Polynomial.eval₂_map]

/-- The usual two-parameter coaction identity, deduced from the pointwise definition. -/
theorem exp_coaction {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (a : A) :
    (φ a).map φ.toRingHom =
      ((φ a).map Polynomial.C).comp (Polynomial.C Polynomial.X + Polynomial.X) := by
  let ca : A →ₐ[k] Polynomial A := Polynomial.CAlgHom
  let cb : Polynomial A →ₐ[k] Polynomial (Polynomial A) := Polynomial.CAlgHom
  have first := expPoint_natural φ ca cb Polynomial.X
  unfold ca at first
  rw [expPoint_universal] at first
  have law := expPoint_add h (cb.comp ca) (cb Polynomial.X) Polynomial.X
  unfold ca at law
  rw [← first] at law
  have e := DFunLike.congr_fun law a
  rw [expPoint_substitution, Polynomial.comp_X, expPoint_substitution] at e
  exact e

theorem exp_derivative_translation (p : Polynomial A) :
    Polynomial.eval 0 (Polynomial.derivative
      ((p.map Polynomial.C).comp (Polynomial.C Polynomial.X + Polynomial.X))) =
      Polynomial.derivative p := by
  rw [Polynomial.derivative_comp, Polynomial.derivative_map, Polynomial.derivative_add,
    Polynomial.derivative_C, Polynomial.derivative_X, zero_add, one_mul,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    add_zero, Polynomial.eval_map, Polynomial.eval₂_C_X]

theorem expTangent_intertwine {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (a : A) :
    φ (expTangent h a) = Polynomial.derivative (φ a) := by
  have eq := congrArg (fun q => Polynomial.eval 0 (Polynomial.derivative q)) (exp_coaction h a)
  rw [Polynomial.derivative_map, Polynomial.eval_zero_map, exp_derivative_translation] at eq
  exact eq

end ZariskiCancellationCharZeroDimThree
