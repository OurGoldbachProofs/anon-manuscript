import AlgebraicLifting.Macaulay.VertexSlice

/-! A polynomial deformation with an invertible fiber and flat specialization at the vertex. -/

set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace AlgebraicLifting.Macaulay
open MvPolynomial Matrix Finset MixedVolume Intersection
variable {n : ℕ} {d : Fin n → ℕ}
variable {K : Type} [Field K] {f : Fin n → Form n K}

def vertexPath (d : Fin n → ℕ) (f : Fin n → Form n K) (i : Fin n) : Form n (Polynomial K) :=
  C (1 - Polynomial.X) * MvPolynomial.map Polynomial.C (f i) +
    C Polynomial.X * powers d i

theorem vertexPath_hom (hf : ∀ i, (f i).IsHomogeneous (d i)) (i : Fin n) :
    (vertexPath d f i).IsHomogeneous (d i) :=
  ((hf i |>.map Polynomial.C).C_mul _).add ((powers_hom d i).C_mul _)

theorem vertexPath_one (d : Fin n → ℕ) (f : Fin n → Form n K) :
    (fun i => MvPolynomial.map (Polynomial.evalRingHom (1 : K)) (vertexPath d f i)) = powers d := by
  funext i
  simp [vertexPath,powers,Polynomial.coe_evalRingHom]

theorem vertexPath_zero (d : Fin n → ℕ) (f : Fin n → Form n K) (i : Fin n) :
    MvPolynomial.map PowerSeries.constantCoeff
      (MvPolynomial.map Polynomial.coeToPowerSeries.ringHom (vertexPath d f i)) = f i := by
  have he : (PowerSeries.constantCoeff.comp Polynomial.coeToPowerSeries.ringHom).comp
      (Polynomial.C : K →+* Polynomial K) = RingHom.id K := by
    ext r
    simp
  rw [MvPolynomial.map_map]
  simp [vertexPath,MvPolynomial.map_map,he,MvPolynomial.map_id]

theorem vertexPath_det (d : Fin n → ℕ) (f : Fin n → Form n K) :
    (matrixFor d 1 (vertexPath d f)).det ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.evalRingHom (1 : K)) h
  rw [RingHom.map_det,map_zero] at he
  change ((matrixFor d 1 (vertexPath d f)).map (Polynomial.evalRingHom (1 : K))).det = 0 at he
  rw [map_matrix,vertexPath_one,matrix_powers,det_one] at he
  exact one_ne_zero he

theorem vertexPath_generic (hf : ∀ i, (f i).IsHomogeneous (d i)) (s : Rows d) :
    let F := fun i => MvPolynomial.map Polynomial.coeToPowerSeries.ringHom (vertexPath d f i)
    MvPolynomial.map (extendSeries K) (monomial s.val 1) ∈
      (rowIdeal F).map (MvPolynomial.map (extendSeries K)) := by
  let φ : Polynomial K →+* GenericField K :=
    (extendSeries K).comp Polynomial.coeToPowerSeries.ringHom
  have hi : Function.Injective φ :=
    (IsFractionRing.injective (PowerSeries K) (GenericField K)).comp (Polynomial.coe_injective K)
  have hn : φ (matrixFor d 1 (vertexPath d f)).det ≠ 0 := by
    rw [← map_zero φ]
    exact hi.ne (vertexPath_det d f)
  rw [RingHom.map_det] at hn
  change ((matrixFor d 1 (vertexPath d f)).map φ).det ≠ 0 at hn
  rw [map_matrix] at hn
  intro F
  rw [rowIdeal_eq,Ideal.map_span,← Set.range_comp,map_monomial,map_one]
  have e : (MvPolynomial.map (extendSeries K)) ∘ F =
      fun i => MvPolynomial.map φ (vertexPath d f i) :=
    funext fun _ => MvPolynomial.map_map _ _ _
  rw [e]
  apply span_of_matrix (o := 1) (g := fun i => MvPolynomial.map φ (vertexPath d f i))
    (fun i => (vertexPath_hom hf i).map φ)
  exact mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn)⟩

/-- No nontrivial common zero implies surjectivity in the critical degree.
Specialize relations over the field of Laurent series at the isolated vertex,
then remove the local denominator by taking the homogeneous slice. -/
theorem no_root_span [IsAlgClosed K] (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hz : ¬ ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, eval x (f i) = 0) (s : Rows d) :
    monomial s.val (1 : K) ∈ Ideal.span (Set.range f) := by
  let F := fun i => MvPolynomial.map Polynomial.coeToPowerSeries.ringHom (vertexPath d f i)
  have H := specialize_relation f (vertex_isolated hd hf hz) F (vertexPath_zero d f)
    (monomial s.val 1) (vertexPath_generic hf s)
  rw [map_monomial,map_one] at H
  exact span_of_vertex hf (row_hom s) H

end AlgebraicLifting.Macaulay
