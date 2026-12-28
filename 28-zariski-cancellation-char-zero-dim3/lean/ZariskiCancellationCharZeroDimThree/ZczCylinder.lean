import ZariskiCancellationCharZeroDimThree.ZczPresentation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Charts

variable {k σ R : Type} [CommRing k] [CommRing R] [Algebra k R]

noncomputable section

abbrev Cyl (h : MvPolynomial σ k) := Polynomial (Hyp h)

def base (h : MvPolynomial σ k) (i : σ) : Cyl h := Polynomial.C (coord h i)

theorem base_zero (h : MvPolynomial σ k) : MvPolynomial.aeval (base h) h = 0 := by
  change MvPolynomial.aeval (fun i => Polynomial.CAlgHom (R := k) (coord h i)) h = 0
  rw [transport h (coord h) (Polynomial.CAlgHom (R := k)), vanishes, map_zero]

def cylPoint {h : MvPolynomial σ k} (v : σ → R) (hv : MvPolynomial.aeval v h = 0)
    (w : R) : Cyl h →ₐ[k] R :=
  Polynomial.eval₂AlgHom (atPoint v hv) w (fun _ => Commute.all _ _)

@[simp] theorem cylPoint_base {h : MvPolynomial σ k} (v : σ → R)
    (hv : MvPolynomial.aeval v h = 0) (w : R) (i : σ) :
    cylPoint v hv w (base h i) = v i := by
  simp [cylPoint, base]

@[simp] theorem cylPoint_X {h : MvPolynomial σ k} (v : σ → R)
    (hv : MvPolynomial.aeval v h = 0) (w : R) :
    cylPoint v hv w Polynomial.X = w := by
  simp [cylPoint]

theorem extCyl {h : MvPolynomial σ k} {f g : Cyl h →ₐ[k] R}
    (hf : ∀ i, f (base h i) = g (base h i)) (hw : f Polynomial.X = g Polynomial.X) :
    f = g := Polynomial.algHom_ext' (extHyp hf) hw

end

end ZariskiCancellationCharZeroDimThree.Charts
