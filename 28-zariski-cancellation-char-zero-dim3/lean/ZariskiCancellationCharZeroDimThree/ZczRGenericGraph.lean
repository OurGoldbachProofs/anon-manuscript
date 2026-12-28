import ZariskiCancellationCharZeroDimThree.ZczRCoordinate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ : Type} [CommRing k]

/-- Inclusion of the polynomial ring into its extension by a parameter. -/
noncomputable def resExtend : MvPolynomial σ k →ₐ[k] MvPolynomial σ (Polynomial k) :=
  MvPolynomial.aeval MvPolynomial.X

theorem res_extend_X (i : σ) :
    resExtend (MvPolynomial.X i : MvPolynomial σ k) = MvPolynomial.X i :=
  MvPolynomial.aeval_X _ _

/-- The graph of h over the parameter U. -/
noncomputable def resGeneric (h : MvPolynomial σ k) : MvPolynomial σ (Polynomial k) :=
  resExtend h - MvPolynomial.C Polynomial.X

noncomputable def resGraphForward (h : MvPolynomial σ k) :
    MvPolynomial σ k →ₐ[k] Charts.Hyp (resGeneric h) :=
  (Ideal.Quotient.mkₐ k (Ideal.span {resGeneric h})).comp resExtend

theorem res_graph_value (h : MvPolynomial σ k) :
    resGraphForward h h = algebraMap (Polynomial k) (Charts.Hyp (resGeneric h)) Polynomial.X := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span {resGeneric h})
  have hz : q (resGeneric h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change q (resExtend h - MvPolynomial.C Polynomial.X) = 0 at hz
  rw [map_sub, sub_eq_zero] at hz
  exact hz

noncomputable def resGraphBack (h : MvPolynomial σ k) :
    Charts.Hyp (resGeneric h) →ₐ[k] MvPolynomial σ k :=
  let g := MvPolynomial.aevalTower (Polynomial.aeval h) (MvPolynomial.X (σ := σ))
  Ideal.Quotient.liftₐ _ g (by
    have hid : g.comp resExtend = AlgHom.id k (MvPolynomial σ k) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, res_extend_X, AlgHom.id_apply]
      exact MvPolynomial.aevalTower_X _ _ _
    have hz : g (resGeneric h) = 0 := by
      rw [resGeneric, map_sub, show g (resExtend h) = h from AlgHom.congr_fun hid h]
      dsimp only [g]
      rw [MvPolynomial.aevalTower_C, Polynomial.aeval_X, sub_self]
    have hi : Ideal.span {resGeneric h} ≤ RingHom.ker g :=
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hz)
    exact fun a ha => RingHom.mem_ker.mp (hi ha))

theorem res_graph_back_apply (h : MvPolynomial σ k) (p : MvPolynomial σ (Polynomial k)) :
    resGraphBack h (Ideal.Quotient.mkₐ k (Ideal.span {resGeneric h}) p) =
      MvPolynomial.aevalTower (Polynomial.aeval h) MvPolynomial.X p := rfl

noncomputable def resGenericGraph (h : MvPolynomial σ k) :
    MvPolynomial σ k ≃ₐ[k] Charts.Hyp (resGeneric h) := by
  refine AlgEquiv.ofAlgHom (resGraphForward h) (resGraphBack h) ?_ ?_
  · apply Ideal.Quotient.algHom_ext k
    apply MvPolynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change resGraphForward h (resGraphBack h (Ideal.Quotient.mkₐ k
        (Ideal.span {resGeneric h}) (MvPolynomial.C Polynomial.X))) = _
      rw [res_graph_back_apply, MvPolynomial.aevalTower_C, Polynomial.aeval_X, res_graph_value]
      rfl
    · intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, res_graph_back_apply, MvPolynomial.aevalTower_X,
        resGraphForward, AlgHom.comp_apply, res_extend_X]
      rfl
  · apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, resGraphForward, AlgHom.comp_apply, res_extend_X,
      res_graph_back_apply, MvPolynomial.aevalTower_X, AlgHom.id_apply]

end ZariskiCancellationCharZeroDimThree
