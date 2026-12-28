import ZariskiCancellationCharZeroDimThree.ZczCylinder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Charts

variable {k σ τ : Type} [CommRing k]

/-- Representability using just one natural map. The inverse only has to exist on points. -/
noncomputable def freeChart (h : MvPolynomial σ k)
    (F : ∀ {R : Type} [CommRing R], (τ → R) → (σ → R) × R)
    (eqn : ∀ {R : Type} [CommRing R] [Algebra k R] (a : τ → R),
      MvPolynomial.aeval (F a).1 h = 0)
    (nat : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
      (g : R →ₐ[k] S) (a : τ → R),
      F (fun i => g (a i)) = ((fun i => g ((F a).1 i)), g (F a).2))
    (inj : ∀ {R : Type} [CommRing R] [Algebra k R], Function.Injective (F (R := R)))
    (sur : ∀ {R : Type} [CommRing R] [Algebra k R] (v : σ → R) (w : R),
      MvPolynomial.aeval v h = 0 → ∃ a, F a = (v,w)) :
    Cyl h ≃ₐ[k] MvPolynomial τ k := by
  classical
  let x : τ → MvPolynomial τ k := MvPolynomial.X
  let f := cylPoint (F x).1 (eqn x) (F x).2
  let hh := sur (base h) Polynomial.X (base_zero h)
  let a := Classical.choose hh
  have ha : F a = (base h, Polynomial.X) := Classical.choose_spec hh
  let g : MvPolynomial τ k →ₐ[k] Cyl h := MvPolynomial.aeval a
  have hg : (fun i => g (x i)) = a := funext (MvPolynomial.aeval_X _)
  have hb : (fun i => f (a i)) = x := by
    apply inj
    rw [nat (R := Cyl h) (S := MvPolynomial τ k) f a, ha]
    simp [f]
  have hc := nat (R := MvPolynomial τ k) (S := Cyl h) g x
  rw [hg, ha] at hc
  refine AlgEquiv.ofAlgHom f g (MvPolynomial.algHom_ext fun i => ?_) (extCyl (R := Cyl h) (h := h) (f := g.comp f) (g := AlgHom.id k (Cyl h)) ?_ ?_)
  · change f (g (x i)) = x i
    rw [show g (x i) = a i from congrFun hg i]
    exact congrFun hb i
  · intro i
    simp only [AlgHom.comp_apply, f, cylPoint_base, AlgHom.id_apply]
    exact congrFun (congrArg Prod.fst hc.symm) i
  · simp only [AlgHom.comp_apply, f, cylPoint_X, AlgHom.id_apply]
    exact congrArg Prod.snd hc.symm

end ZariskiCancellationCharZeroDimThree.Charts
