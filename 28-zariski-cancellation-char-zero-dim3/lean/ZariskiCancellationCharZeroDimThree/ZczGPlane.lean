import ZariskiCancellationCharZeroDimThree.ZczGTestRings
import ZariskiCancellationCharZeroDimThree.ZczGLine
import ZariskiCancellationCharZeroDimThree.ZczGEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type} [CommRing k]

noncomputable def guptaPlane (k : Type) [CommRing k] : MvPolynomial (Fin 2) k :=
  let z : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let t : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  z ^ 4 + t + t ^ 6

theorem gupta_plane_eval {R : Type} [CommRing R] [Algebra k R] (v : Fin 2 → R) :
    MvPolynomial.aeval v (guptaPlane k) = v 0 ^ 4 + v 1 + v 1 ^ 6 := by
  simp only [guptaPlane, map_add, map_pow, MvPolynomial.aeval_X]

/-- The quotient of the plane by the Gupta line is a polynomial algebra.
Both maps are supplied explicitly. -/
noncomputable def guptaPlaneEquiv (k : Type) [Field k] [CharP k 2] :
    Charts.Hyp (guptaPlane k) ≃ₐ[k] Polynomial k := by
  let v : Fin 2 → Polynomial k := ![guptaP Polynomial.X, Polynomial.X ^ 4]
  have hv : MvPolynomial.aeval v (guptaPlane k) = 0 := by
    rw [gupta_plane_eval]
    exact gupta_line_zero Polynomial.X
  let f := Charts.atPoint v hv
  have : Nontrivial (Charts.Hyp (guptaPlane k)) := ⟨0, 1, fun h => zero_ne_one (show (0 : Polynomial k) = 1 by simpa using congrArg f h)⟩
  have : CharP (Charts.Hyp (guptaPlane k)) 2 := gupta_test_characteristic k _
  let z := Charts.coord (guptaPlane k) 0
  let t := Charts.coord (guptaPlane k) 1
  let g : Polynomial k →ₐ[k] Charts.Hyp (guptaPlane k) := Polynomial.aeval (guptaH z t)
  have hq : z ^ 4 + t + t ^ 6 = 0 := by
    rw [← gupta_plane_eval (k := k) (Charts.coord (guptaPlane k))]
    exact Charts.vanishes _
  have hfz : f z = guptaP Polynomial.X := Charts.atPoint_coord _ _ _
  have hft : f t = Polynomial.X ^ 4 := Charts.atPoint_coord _ _ _
  refine AlgEquiv.ofAlgHom f g (Polynomial.algHom_ext ?_) (Charts.extHyp ?_)
  · change f (Polynomial.aeval _ Polynomial.X) = Polynomial.X
    rw [Polynomial.aeval_X]
    simp only [guptaH, guptaQ, map_add, map_pow, hfz, hft]
    exact gupta_h_line Polynomial.X
  · intro i
    change g (f (Charts.coord (guptaPlane k) i)) = Charts.coord (guptaPlane k) i
    fin_cases i
    · change g (f z) = z
      rw [hfz, guptaP, map_add, map_pow, map_pow]
      simp only [g, Polynomial.aeval_X]
      exact (gupta_line_inverse z t hq).1
    · change g (f t) = t
      rw [hft, map_pow]
      simp only [g, Polynomial.aeval_X]
      exact (gupta_line_inverse z t hq).2

end ZariskiCancellationCharZeroDimThree
