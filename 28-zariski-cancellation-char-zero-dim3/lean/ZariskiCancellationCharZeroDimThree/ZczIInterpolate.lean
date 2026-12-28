import ZariskiCancellationCharZeroDimThree.ZczEAction
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Asanuma

noncomputable section

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Evaluation in a scalar of the ground field, regarded as an algebra map. -/
def fiber (B : Type) [CommRing B] [Algebra k B] (t : k) : Polynomial B →ₐ[k] B :=
  Polynomial.aevalTower (AlgHom.id k B) (algebraMap k B t)

theorem fiber_eval (t : k) (p : Polynomial B) :
    fiber B t p = p.eval (algebraMap k B t) := rfl

@[simp] theorem fiber_C (t : k) (a : B) : fiber B t (Polynomial.C a) = a :=
  Polynomial.aevalTower_C _ _ _

@[simp] theorem fiber_X (t : k) :
    fiber B t Polynomial.X = algebraMap k B t := Polynomial.aevalTower_X _ _

theorem fiber_zero (p : Polynomial B) : fiber B (0 : k) p = p.eval 0 := by
  rw [fiber_eval, map_zero]

variable [Infinite k] [IsDomain B]

/-- Agreement on the punctured scalar line suffices. Multiplication by X
supplies the missing evaluation at zero without counting units. -/
theorem punctured_ext {p q : Polynomial B}
    (h : ∀ u : kˣ, p.eval (algebraMap k B (u : k)) = q.eval (algebraMap k B (u : k))) :
    p = q := by
  apply mul_left_cancel₀ Polynomial.X_ne_zero
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (algebraMap k B).injective)
  rintro _ ⟨t, rfl⟩
  change (Polynomial.X * p).eval _ = (Polynomial.X * q).eval _
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X]
  by_cases ht : t = 0
  · rw [ht, map_zero, zero_mul, zero_mul]
  · exact congrArg (algebraMap k B t * ·) (h (Units.mk0 t ht))

/-- Polynomial interpolation of a family of algebra maps respects all
algebra operations, including the scalar structure. -/
def interpolant (F : kˣ → A →ₐ[k] B) (H : A → Polynomial B)
    (hH : ∀ (u : kˣ) a, (H a).eval (algebraMap k B (u : k)) = F u a) :
    A →ₐ[k] Polynomial B where
  toFun := H
  map_zero' := by
    apply punctured_ext (k := k)
    intro u
    rw [hH, map_zero, Polynomial.eval_zero]
  map_one' := by
    apply punctured_ext (k := k)
    intro u
    rw [hH, map_one, Polynomial.eval_one]
  map_add' a b := by
    apply punctured_ext (k := k)
    intro u
    rw [hH, map_add, Polynomial.eval_add, hH, hH]
  map_mul' a b := by
    apply punctured_ext (k := k)
    intro u
    rw [hH, map_mul, Polynomial.eval_mul, hH, hH]
  commutes' c := by
    apply punctured_ext (k := k)
    intro u
    rw [hH, AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.eval_C]

end

end ZariskiCancellationCharZeroDimThree.Asanuma
