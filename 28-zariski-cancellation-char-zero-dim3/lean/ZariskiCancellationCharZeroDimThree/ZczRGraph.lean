import ZariskiCancellationCharZeroDimThree.ZczREquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

/-- When m = 0 the equation is a graph over x,z,t. -/
noncomputable def resGraphEquiv (d : Polynomial k) (P : MvPolynomial (Fin 3) k) :
    Charts.Hyp (resEquation d 0 P) ≃ₐ[k] MvPolynomial (Fin 3) k := by
  let h := resEquation d 0 P
  let X : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  let v := ![X 0,P,X 1,X 2]
  have hv : MvPolynomial.aeval v h = 0 := by
    rw [res_equation_iff, pow_zero, one_mul]
    change P = MvPolynomial.aeval ![X 0,X 1,X 2] P
    rw [res_triple_eta X, MvPolynomial.aeval_X_left]
    rfl
  let f := Charts.atPoint v hv
  let u := Charts.coord h
  let g : MvPolynomial (Fin 3) k →ₐ[k] Charts.Hyp h := MvPolynomial.aeval ![u 0,u 2,u 3]
  have hh := (res_equation_iff d 0 P u).mp (Charts.vanishes h)
  rw [pow_zero, one_mul] at hh
  refine AlgEquiv.ofAlgHom f g (MvPolynomial.algHom_ext ?_) (Charts.extHyp ?_)
  · intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [g]
    rw [MvPolynomial.aeval_X]
    fin_cases i
    · exact Charts.atPoint_coord v hv 0
    · exact Charts.atPoint_coord v hv 2
    · exact Charts.atPoint_coord v hv 3
  · intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    dsimp only [f]
    rw [Charts.atPoint_coord]
    fin_cases i
    · exact MvPolynomial.aeval_X ![u 0,u 2,u 3] 0
    · exact hh.symm
    · exact MvPolynomial.aeval_X ![u 0,u 2,u 3] 1
    · exact MvPolynomial.aeval_X ![u 0,u 2,u 3] 2

end ZariskiCancellationCharZeroDimThree
