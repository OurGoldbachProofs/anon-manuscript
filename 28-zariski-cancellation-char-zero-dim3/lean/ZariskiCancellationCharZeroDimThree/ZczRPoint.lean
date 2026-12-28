import ZariskiCancellationCharZeroDimThree.ZczPresentation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k σ τ : Type} [CommRing k]

/-- A pair of natural point transformations inverse on the defining
hypersurfaces yields an algebra equivalence. Arbitrary test algebras are
essential since the quotient algebras need not be reduced. -/
noncomputable def residualPointEquiv (h : MvPolynomial σ k) (g : MvPolynomial τ k)
    (F : ∀ {R : Type} [CommRing R] [Algebra k R], (τ → R) → σ → R)
    (G : ∀ {R : Type} [CommRing R] [Algebra k R], (σ → R) → τ → R)
    (hf : ∀ {R : Type} [CommRing R] [Algebra k R] (v : τ → R),
      MvPolynomial.aeval v g = 0 → MvPolynomial.aeval (F v) h = 0)
    (hg : ∀ {R : Type} [CommRing R] [Algebra k R] (v : σ → R),
      MvPolynomial.aeval v h = 0 → MvPolynomial.aeval (G v) g = 0)
    (nf : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (e : R →ₐ[k] S) (v : τ → R), F (fun i => e (v i)) = fun i => e (F v i))
    (ng : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (e : R →ₐ[k] S) (v : σ → R), G (fun i => e (v i)) = fun i => e (G v i))
    (fg : ∀ {R : Type} [CommRing R] [Algebra k R] (v : σ → R),
      MvPolynomial.aeval v h = 0 → F (G v) = v)
    (gf : ∀ {R : Type} [CommRing R] [Algebra k R] (v : τ → R),
      MvPolynomial.aeval v g = 0 → G (F v) = v) :
    Charts.Hyp h ≃ₐ[k] Charts.Hyp g := by
  let f := Charts.atPoint (F (Charts.coord g)) (hf _ (Charts.vanishes g))
  let q := Charts.atPoint (G (Charts.coord h)) (hg _ (Charts.vanishes h))
  have hfq := ng f (Charts.coord h)
  have hqf := nf q (Charts.coord g)
  simp only [f, q, Charts.atPoint_coord, fg _ (Charts.vanishes h),
    gf _ (Charts.vanishes g)] at hfq hqf
  refine AlgEquiv.ofAlgHom f q (Charts.extHyp ?_) (Charts.extHyp ?_)
  · intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [q]
    rw [Charts.atPoint_coord]
    exact congrFun hfq.symm i
  · intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [f]
    rw [Charts.atPoint_coord]
    exact congrFun hqf.symm i

end ZariskiCancellationCharZeroDimThree
