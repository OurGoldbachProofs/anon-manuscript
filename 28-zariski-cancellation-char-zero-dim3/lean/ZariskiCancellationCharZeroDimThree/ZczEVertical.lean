import ZariskiCancellationCharZeroDimThree.ZczEInvariants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

def expVertical (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A] :
    Polynomial A →ₐ[k] Polynomial (Polynomial A) :=
  Polynomial.aevalTower (Polynomial.CAlgHom.comp Polynomial.CAlgHom)
    (Polynomial.C Polynomial.X + Polynomial.X)

theorem expVertical_C (f : Polynomial A →ₐ[k] B) (t : B) (a : A) :
    expPoint (expVertical k A) f t (Polynomial.C a) = f (Polynomial.C a) := by
  rw [expPoint, AlgHom.comp_apply, expVertical, Polynomial.aevalTower_C,
    AlgHom.comp_apply, Polynomial.CAlgHom_apply, Polynomial.aevalTower_C]
  rfl

theorem expVertical_X (f : Polynomial A →ₐ[k] B) (t : B) :
    expPoint (expVertical k A) f t Polynomial.X = f Polynomial.X + t := by
  rw [expPoint, AlgHom.comp_apply, expVertical, Polynomial.aevalTower_X,
    map_add, Polynomial.aevalTower_C, Polynomial.aevalTower_X]

theorem expVertical_action : IsExpMap (expVertical k A) := by
  intro R _ _ f
  constructor
  · apply Polynomial.algHom_ext'
    · exact AlgHom.ext (expVertical_C f 0)
    · rw [expVertical_X, add_zero]
  · intro s t
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, expVertical_C]
    · rw [expVertical_X, expVertical_X, expVertical_X, add_assoc]

theorem expVertical_fixed (p : Polynomial A) :
    p ∈ expFixed (expVertical k A) ↔ Polynomial.C (p.eval 0) = p := by
  constructor
  · intro h
    let f := AlgHom.id k (Polynomial A)
    have he : expPoint (expVertical k A) f (-Polynomial.X) =
        Polynomial.CAlgHom.comp (Polynomial.aevalTower (AlgHom.id k A) 0) := by
      apply Polynomial.algHom_ext'
      · apply AlgHom.ext
        intro a
        simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, expVertical_C,
          Polynomial.aevalTower_C, f, AlgHom.id_apply]
      · rw [expVertical_X, AlgHom.comp_apply, Polynomial.aevalTower_X, map_zero]
        exact add_neg_cancel _
    have eq := expFixed_eval h f (-Polynomial.X)
    rw [he] at eq
    exact eq
  · intro h
    rw [← h, mem_expFixed_iff_points]
    exact fun _ _ _ f t => expVertical_C f t _

theorem expVertical_nonconstant [Nontrivial A] :
    expVertical k A ≠ Polynomial.CAlgHom := by
  intro h
  have hm : (Polynomial.X : Polynomial A) ∈ expFixed (expVertical k A) := by rw [h]; rfl
  rw [expVertical_fixed, Polynomial.eval_X, map_zero] at hm
  exact Polynomial.X_ne_zero hm.symm

end ZariskiCancellationCharZeroDimThree
