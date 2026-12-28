import ZariskiCancellationCharZeroDimThree.ZczEAction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {A B : Type v} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

/-- Invariants of one polynomial family. -/
def expFixed (φ : A →ₐ[k] Polynomial A) : Subalgebra k A :=
  φ.equalizer Polynomial.CAlgHom

theorem mem_expFixed (φ : A →ₐ[k] Polynomial A) (a : A) :
    a ∈ expFixed φ ↔ φ a = Polynomial.C a := Iff.rfl

theorem expFixed_eval {φ : A →ₐ[k] Polynomial A} {a : A} (ha : a ∈ expFixed φ)
    (f : A →ₐ[k] B) (s : B) : expPoint φ f s a = f a := by
  rw [expPoint, AlgHom.comp_apply, (mem_expFixed φ a).mp ha, Polynomial.aevalTower_C]

theorem mem_expFixed_iff_points (φ : A →ₐ[k] Polynomial A) (a : A) :
    a ∈ expFixed φ ↔ ∀ (R : Type v) [CommRing R] [Algebra k R]
      (f : A →ₐ[k] R) (t : R), expPoint φ f t a = f a := by
  constructor
  · intro ha R _ _ f t
    exact expFixed_eval ha f t
  · intro h
    have e := h (Polynomial A) Polynomial.CAlgHom Polynomial.X
    rw [expPoint_universal] at e
    exact e

theorem expFixed_eq_top_iff (φ : A →ₐ[k] Polynomial A) :
    expFixed φ = ⊤ ↔ φ = Polynomial.CAlgHom := by
  constructor
  · intro h
    apply AlgHom.ext
    intro a
    exact (mem_expFixed φ a).mp (by rw [h]; exact Set.mem_univ a)
  · rintro rfl
    exact top_unique fun _ _ => rfl

theorem expFixed_iff_natDegree {φ : A →ₐ[k] Polynomial A} (h : IsExpMap φ) (a : A) :
    a ∈ expFixed φ ↔ (φ a).natDegree = 0 := by
  rw [mem_expFixed]
  constructor
  · intro ha
    rw [ha, Polynomial.natDegree_C]
  · intro hd
    have e := DFunLike.congr_fun (expPoint_zero h (AlgHom.id k A)) a
    change Polynomial.aevalTower (AlgHom.id k A) 0 (φ a) = a at e
    have c := Polynomial.eq_C_of_natDegree_eq_zero hd
    rw [c, Polynomial.aevalTower_C, AlgHom.id_apply] at e
    exact c.trans (congrArg Polynomial.C e)

end ZariskiCancellationCharZeroDimThree
