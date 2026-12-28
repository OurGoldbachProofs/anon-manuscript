import ZariskiCancellationCharZeroDimThree.ZczRAmbientPair
import ZariskiCancellationCharZeroDimThree.ZczEObstruction
import ZariskiCancellationCharZeroDimThree.ZczLAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

/-- A coordinate in k[z,t] is the inverse image of z under a k-algebra
automorphism of the whole plane. -/
def IsPlaneCoordinate (f : MvPolynomial (Fin 2) k) : Prop :=
  ∃ e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k, e f = MvPolynomial.X 0

/-- The unperturbed equation in four variables. -/
noncomputable def coordinateThreefold (m : ℕ) (f : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 ^ m * MvPolynomial.X 1 -
    MvPolynomial.aeval ![MvPolynomial.X 2,MvPolynomial.X 3] f

theorem coordinate_threefold_eq (m : ℕ) (f : MvPolynomial (Fin 2) k) :
    coordinateThreefold m f = coordinateModification m f 0 := by
  simp only [coordinateThreefold, coordinateModification, map_zero, mul_zero, add_zero]

theorem coordinate_threefold_over_x (m : ℕ) {f : MvPolynomial (Fin 2) k}
    (hf : IsPlaneCoordinate f) :
    ∃ φ : Charts.Hyp (coordinateThreefold m f) ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ (Charts.coord (coordinateThreefold m f) 0) = MvPolynomial.X 0 := by
  obtain ⟨e, he⟩ := hf
  rw [coordinate_threefold_eq]
  exact coordinate_modification_equiv m f 0 e he

noncomputable def coordinateThreefoldEquiv (m : ℕ) {f : MvPolynomial (Fin 2) k}
    (hf : IsPlaneCoordinate f) :
    Charts.Hyp (coordinateThreefold m f) ≃ₐ[k] MvPolynomial (Fin 3) k :=
  Classical.choose (coordinate_threefold_over_x m hf)

theorem coordinate_threefold_x (m : ℕ) {f : MvPolynomial (Fin 2) k}
    (hf : IsPlaneCoordinate f) :
    coordinateThreefoldEquiv m hf (Charts.coord (coordinateThreefold m f) 0) =
      MvPolynomial.X 0 :=
  Classical.choose_spec (coordinate_threefold_over_x m hf)

theorem res_counterexample_requires_noncoordinate (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (hn : ¬ Nonempty (Charts.Hyp (resEquation Polynomial.X m P) ≃ₐ[k] MvPolynomial (Fin 3) k)) :
    ¬ IsPlaneCoordinate (resSpecialize P) := by
  rintro ⟨e, he⟩
  obtain ⟨φ, _⟩ := res_special_fiber m P e he
  exact hn ⟨φ⟩

theorem res_exp_invariants [Nontrivial k] (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (hf : IsPlaneCoordinate (resSpecialize P)) :
    ML_exp k (Charts.Hyp (resEquation Polynomial.X m P)) = ⊥ ∧
    DK_exp k (Charts.Hyp (resEquation Polynomial.X m P)) = ⊤ := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨φ, _⟩ := res_special_fiber m P e he
  exact ⟨(ML_exp_bottom_iff φ).mpr (ML_exp_polynomial _ _),
    (DK_exp_top_iff φ).mpr (DK_exp_polynomial _ _)⟩

theorem res_ordinary_invariants [CharZero k] [IsDomain k] (m : ℕ)
    (P : MvPolynomial (Fin 3) k) (hf : IsPlaneCoordinate (resSpecialize P)) :
    ML k (Charts.Hyp (resEquation Polynomial.X m P)) = ⊥ ∧
    DK k (Charts.Hyp (resEquation Polynomial.X m P)) = ⊤ := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨φ, _⟩ := res_special_fiber m P e he
  exact ⟨(ML_bot_iff_of_equiv φ).mpr ML_polynomial, (DK_top_iff_of_equiv φ).mpr DK_polynomial⟩

end ZariskiCancellationCharZeroDimThree
