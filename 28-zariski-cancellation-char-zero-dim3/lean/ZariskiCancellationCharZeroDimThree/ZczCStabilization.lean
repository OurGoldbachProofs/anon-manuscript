import ZariskiCancellationCharZeroDimThree.ZczCFunctor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Stable

variable {R : Type} [CommRing R]

variable (k : Type) [CommRing k]

noncomputable section

def polynomial (n : ℕ) : MvPolynomial (Vars n) k := equation MvPolynomial.X
abbrev Family (n : ℕ) := Charts.Hyp (polynomial k n)

variable {k} [Algebra k R] {n : ℕ}

theorem eval_poly (a : Vars n → R) : MvPolynomial.aeval a (polynomial k n) = equation a := by
  have hm := map_equation (R := MvPolynomial (Vars n) k) (S := R)
    (MvPolynomial.aeval (R := k) a) MvPolynomial.X
  simpa only [polynomial, MvPolynomial.aeval_X] using hm.symm

variable (k)

def indexedCylinder (n : ℕ) : Polynomial (Family k n) ≃ₐ[k] MvPolynomial (Vars n) k :=
  Charts.freeChart (polynomial k n) chart
    (fun a => (eval_poly (chart a).1).trans (chart_eq a)) (fun g a => map_chart g a)
    (fun he => chart_inj he) (fun v w h => ⟨recover v w, chart_cyl v w ((eval_poly v).symm.trans h)⟩)

/-- The index n counts the extra variables after U₁. This is the product family. -/
def chitayatCylinder (n : ℕ) :
    Polynomial (Family k n) ≃ₐ[k] MvPolynomial (Fin (n+1+4)) k :=
  (indexedCylinder k n).trans (MvPolynomial.renameEquiv k
    (Fintype.equivFinOfCardEq (vars_card n)))

def fourfoldCylinder : Polynomial (Family k 0) ≃ₐ[k] MvPolynomial (Fin 5) k :=
  chitayatCylinder k 0

end

end ZariskiCancellationCharZeroDimThree.Stable
