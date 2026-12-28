import ZariskiCancellationCharZeroDimThree.ZczRPlane
import ZariskiCancellationCharZeroDimThree.ZczRGraph

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]


theorem res_graph_x (d : Polynomial k) (P : MvPolynomial (Fin 3) k) :
    resGraphEquiv d P (Charts.coord (resEquation d 0 P) 0) = MvPolynomial.X 0 := by
  unfold resGraphEquiv
  simp only [AlgEquiv.ofAlgHom_apply, Charts.atPoint_coord]
  rfl

theorem res_step_x (d : Polynomial k) (m : ℕ) (G : MvPolynomial (Fin 3) k) :
    resStepEquiv d m G (Charts.coord (resEquation d (m + 1) (resNormal d G)) 0) =
      Charts.coord (resEquation d m (resNext d G)) 0 := by
  simp only [resStepEquiv, residualPointEquiv, AlgEquiv.ofAlgHom_apply, Charts.atPoint_coord]
  rfl

theorem res_rectify_x (e : MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k)
    (he : e (MvPolynomial.X 0) = MvPolynomial.X 0)
    (d : Polynomial k) (m : ℕ) (P : MvPolynomial (Fin 3) k) :
    resRectifyEquiv e he d m P (Charts.coord (resEquation d m P) 0) =
      Charts.coord (resEquation d m (e P)) 0 := by
  simp only [resRectifyEquiv, residualPointEquiv, AlgEquiv.ofAlgHom_apply, Charts.atPoint_coord]
  let v := Charts.coord (resEquation d m (e P))
  change MvPolynomial.aeval ![v 0,v 2,v 3] (e (MvPolynomial.X 0)) = v 0
  rw [he, MvPolynomial.aeval_X]
  rfl

end ZariskiCancellationCharZeroDimThree
