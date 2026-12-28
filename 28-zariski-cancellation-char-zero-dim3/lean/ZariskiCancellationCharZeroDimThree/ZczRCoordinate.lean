import ZariskiCancellationCharZeroDimThree.ZczRReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

/-- Specialization of P to the plane x = 0. -/
noncomputable def resSpecialize : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![0,MvPolynomial.X 0,MvPolynomial.X 1]

theorem res_specialize_congruence (P : MvPolynomial (Fin 3) k) :
    MvPolynomial.X 0 ∣ P - resPlane (resSpecialize P) := by
  let X : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have he : resPlane (resSpecialize P) = MvPolynomial.aeval ![0,X 1,X 2] P := by
    unfold resSpecialize
    rw [res_map_eval, map_zero, res_plane_z, res_plane_t]
  have hd : ∀ i : Fin 3, X 0 ∣ X i - ![0,X 1,X 2] i := by
    intro i
    fin_cases i
    · change X 0 ∣ X 0 - 0
      rw [sub_zero]
    · change X 0 ∣ X 1 - X 1
      rw [sub_self]; exact dvd_zero _
    · change X 0 ∣ X 2 - X 2
      rw [sub_self]; exact dvd_zero _
  have hc := res_dvd_sub_eval _ hd P
  rw [he]
  simpa only [X, MvPolynomial.aeval_X_left, AlgHom.id_apply] using hc

/-- A coordinate special fiber suffices, with no restriction on higher
powers of x in P or on the characteristic of k. -/
theorem res_special_fiber (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e (resSpecialize P) = MvPolynomial.X 0) :
    ∃ φ : Charts.Hyp (resEquation Polynomial.X m P) ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ (Charts.coord (resEquation Polynomial.X m P) 0) = MvPolynomial.X 0 := by
  apply res_plane_equiv _ m P _ e he
  rw [Polynomial.aeval_X]
  exact res_specialize_congruence P

/-- The literal equation x^m y = f(z,t) + x g(x,z,t). -/
noncomputable def coordinateModification (m : ℕ) (f : MvPolynomial (Fin 2) k)
    (g : MvPolynomial (Fin 3) k) : MvPolynomial (Fin 4) k :=
  let X : Fin 4 → MvPolynomial (Fin 4) k := MvPolynomial.X
  X 0 ^ m * X 1 - (MvPolynomial.aeval ![X 2,X 3] f +
    X 0 * MvPolynomial.aeval ![X 0,X 2,X 3] g)

theorem coordinate_modification_eq (m : ℕ) (f : MvPolynomial (Fin 2) k)
    (g : MvPolynomial (Fin 3) k) :
    coordinateModification m f g =
      resEquation Polynomial.X m (resPlane f + MvPolynomial.X 0 * g) := by
  simp only [coordinateModification, resEquation, Polynomial.aeval_X, map_add, map_mul,
    MvPolynomial.aeval_X, resPlane, ← Charts.transport]
  congr 4
  funext i
  fin_cases i
  · change _ = MvPolynomial.aeval _ (MvPolynomial.X 1)
    rw [MvPolynomial.aeval_X]
    rfl
  · change _ = MvPolynomial.aeval _ (MvPolynomial.X 2)
    rw [MvPolynomial.aeval_X]
    rfl

theorem coordinate_modification_equiv (m : ℕ) (f : MvPolynomial (Fin 2) k)
    (g : MvPolynomial (Fin 3) k) (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e f = MvPolynomial.X 0) :
    ∃ φ : Charts.Hyp (coordinateModification m f g) ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ (Charts.coord (coordinateModification m f g) 0) = MvPolynomial.X 0 := by
  rw [coordinate_modification_eq]
  apply res_plane_equiv _ m _ f e he
  rw [Polynomial.aeval_X, add_sub_cancel_left]
  exact dvd_mul_right _ _

end ZariskiCancellationCharZeroDimThree
