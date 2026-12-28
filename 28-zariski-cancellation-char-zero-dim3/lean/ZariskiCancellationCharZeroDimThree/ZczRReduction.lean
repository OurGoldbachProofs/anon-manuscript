import ZariskiCancellationCharZeroDimThree.ZczROverLine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

/-- Rectification modulo d lifts across every exponent. At no point
is d assumed to be a nonzerodivisor. -/
theorem res_normal_equiv (d : Polynomial k) (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (h : Polynomial.aeval (MvPolynomial.X 0) d ∣ P - MvPolynomial.X 1) :
    ∃ e : Charts.Hyp (resEquation d m P) ≃ₐ[k] MvPolynomial (Fin 3) k,
      e (Charts.coord (resEquation d m P) 0) = MvPolynomial.X 0 := by
  induction m generalizing P with
  | zero => exact ⟨resGraphEquiv d P, res_graph_x d P⟩
  | succ m ih =>
    obtain ⟨G, rfl⟩ := res_exists_normal h
    obtain ⟨e, he⟩ := ih _ (res_next_congruent d G)
    exact ⟨(resStepEquiv d m G).trans e,
      by rw [AlgEquiv.trans_apply, res_step_x, he]⟩

/-- The change of the other two variables may depend on x, provided
it fixes x and is invertible over k. -/
theorem res_over_line_equiv (d : Polynomial k) (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (he : e (MvPolynomial.X 0) = MvPolynomial.X 0)
    (h : Polynomial.aeval (MvPolynomial.X 0) d ∣ e P - MvPolynomial.X 1) :
    ∃ φ : Charts.Hyp (resEquation d m P) ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ (Charts.coord (resEquation d m P) 0) = MvPolynomial.X 0 := by
  obtain ⟨φ, hφ⟩ := res_normal_equiv d m _ h
  exact ⟨(resRectifyEquiv e he d m P).trans φ,
    by rw [AlgEquiv.trans_apply, res_rectify_x, hφ]⟩

/-- If P agrees modulo d(x) with a coordinate of the z,t plane, the
hypersurface d(x)^m y = P is affine three-space over the x-line. -/
theorem res_plane_equiv (d : Polynomial k) (m : ℕ) (P : MvPolynomial (Fin 3) k)
    (f : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k)
    (he : e f = MvPolynomial.X 0)
    (h : Polynomial.aeval (MvPolynomial.X 0) d ∣ P - resPlane f) :
    ∃ φ : Charts.Hyp (resEquation d m P) ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ (Charts.coord (resEquation d m P) 0) = MvPolynomial.X 0 := by
  apply res_over_line_equiv d m P (resLiftEquiv e) (res_lift_x e.toAlgHom)
  obtain ⟨G, hG⟩ := h
  have hh := congrArg (resLift e.toAlgHom) hG
  rw [map_sub, res_lift_plane, show e.toAlgHom f = MvPolynomial.X 0 from he,
    res_plane_z, map_mul, ← Polynomial.aeval_algHom_apply, res_lift_x] at hh
  exact ⟨_, hh⟩

theorem res_general_perturbation (d : Polynomial k) (m : ℕ)
    (f : MvPolynomial (Fin 2) k) (G : MvPolynomial (Fin 3) k)
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] MvPolynomial (Fin 2) k) (he : e f = MvPolynomial.X 0) :
    let P := resPlane f + Polynomial.aeval (MvPolynomial.X 0) d * G
    ∃ φ : Charts.Hyp (resEquation d m P) ≃ₐ[k] MvPolynomial (Fin 3) k,
      φ (Charts.coord (resEquation d m P) 0) = MvPolynomial.X 0 := by
  apply res_plane_equiv d m _ f e he
  rw [add_sub_cancel_left]
  exact dvd_mul_right _ _

end ZariskiCancellationCharZeroDimThree
