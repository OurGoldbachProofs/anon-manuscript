import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Charts

variable {k σ R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

noncomputable section

abbrev Hyp (h : MvPolynomial σ k) := MvPolynomial σ k ⧸ Ideal.span {h}

def coord (h : MvPolynomial σ k) (i : σ) : Hyp h :=
  Ideal.Quotient.mkₐ k (Ideal.span {h}) (MvPolynomial.X i)

theorem vanishes (h : MvPolynomial σ k) : MvPolynomial.aeval (coord h) h = 0 := by
  have hq : MvPolynomial.aeval (coord h) = Ideal.Quotient.mkₐ k (Ideal.span {h}) :=
    MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ _
  rw [hq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h))

def atPoint {h : MvPolynomial σ k} (v : σ → R) (hv : MvPolynomial.aeval v h = 0) :
    Hyp h →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) (by
    have hi : Ideal.span {h} ≤ RingHom.ker (MvPolynomial.aeval v) :=
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hv)
    exact fun a ha => RingHom.mem_ker.mp (hi ha))

@[simp] theorem atPoint_coord {h : MvPolynomial σ k} (v : σ → R)
    (hv : MvPolynomial.aeval v h = 0) (i : σ) :
    atPoint v hv (coord h i) = v i := by
  change ((atPoint v hv).comp (Ideal.Quotient.mkₐ k _)) (MvPolynomial.X i) = _
  rw [atPoint, Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

theorem extHyp {h : MvPolynomial σ k} {f g : Hyp h →ₐ[k] R}
    (hf : ∀ i, f (coord h i) = g (coord h i)) : f = g :=
  Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext hf)

theorem transport (h : MvPolynomial σ k) (v : σ → R) (f : R →ₐ[k] S) :
    MvPolynomial.aeval (fun i => f (v i)) h = f (MvPolynomial.aeval v h) := by
  rw [← MvPolynomial.comp_aeval]
  rfl

end

end ZariskiCancellationCharZeroDimThree.Charts
