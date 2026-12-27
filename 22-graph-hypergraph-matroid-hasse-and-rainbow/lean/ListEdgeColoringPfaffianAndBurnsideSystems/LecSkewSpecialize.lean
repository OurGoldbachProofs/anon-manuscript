import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


variable {E V : Type} {m d : ℕ} [Fintype E] (J : Slots m ≃ V)
  {R S : Type} [CommRing R] [CommRing S] (I : Sign.Flags E V d)

theorem map_incidence (T : E → Bool → Slots m) (w : E → R) (φ : R →+* S) :
    φ.mapMatrix (incidence T w) = incidence T (φ ∘ w) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, incidence, Matrix.of_apply,
    map_sum, apply_ite φ, map_mul, map_zero, eps, map_neg, map_one, Function.comp_apply]

theorem map_graph (φ : R →+* S) :
    (MvPolynomial.map φ).mapMatrix (graphMatrix J R I) = graphMatrix J S I := by
  rw [graphMatrix, map_incidence, graphMatrix]
  simp [Function.comp_def]

variable [DecidableEq E] [Fintype V] [DecidableEq V]

theorem map_pfaffian (φ : R →+* S) :
    MvPolynomial.map φ (Sign.pfaffian J R I) = Sign.pfaffian J S I := by
  simp [Sign.pfaffian, Sign.matchingPolynomial, MvPolynomial.map_monomial, Sign.signIn]

/-- The universal graph determinant identity, valid after specialization in
every characteristic, including when the pair stabilizer order vanishes. -/
theorem graph_det (J : Slots m ≃ V) (R : Type) [CommRing R] (I : Sign.Flags E V d) :
    (graphMatrix J R I).det = Sign.pfaffian J R I ^ 2 := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom R)) (graph_det_int J I)
  rw [RingHom.map_det, map_graph, map_pow, map_pfaffian] at h
  exact h

end Lec.Skew

