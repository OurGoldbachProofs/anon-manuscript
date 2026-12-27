import ListEdgeColoringPfaffianAndBurnsideSystems.LecParallelRows
import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideExtract
import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideLift
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Wide

variable {m d p r : ℕ} [Fact p.Prime] (J : Anti.I m ≃ Option (Fin d))

theorem edge_moment (hd : d+1 = 2*m) (hp : p = 2*m+r+1) (ho : Odd p) :
    ∃ c : ZMod p, c ≠ 0 ∧ ((M J r p).det ^ (p-1)).coeff (Sign.squarefree (Complete.Edge d)) =
      MvPolynomial.C c * ∏ a, B m r p a ^ (p+r) := by
  rw [← Glynn.formula p, Glynn.extract, Minus.transpose_coeff, Glynn.rows]
  simp only [map_prod, map_pow, swapped_row]
  rw [Apolar.mixed (p-1) (base r p) (direction J r p) (coef r p (Minus.idx J hd))
    (Anti.power (Minus.idx J hd)) (expansion J hd r p)]
  exact extracted hp ho (Minus.idx J hd)

/-- Each bundle contributes a factorial in the coefficient ring.
All extra edges are distinct variables. -/
theorem parallel_unit (hd : d+1 = 2*m) (hp : p = 2*m+r+1) (ho : Odd p) :
    (Sign.pfaffian J (ZMod p) (flags J r) ^ (d+r)).coeff
      (Sign.squarefree (Complete.Edge d ⊕ Y m r)) ≠ 0 := by
  obtain ⟨c,hc,h⟩ := edge_moment J hd hp ho
  unfold M at h
  rw [← RingHom.map_det, Skew.graph_det, RingHom.comp_apply, ← map_pow] at h
  have hh := lift (show r < p by omega) _ c hc h
  have eq : p - 2 = d+r := by omega
  have hdeg := pfaffian_degree J (ZMod p) (flags J r)
  have htop : (Sign.pfaffian J (ZMod p) (flags J r) ^ (p-2)).totalDegree ≤
      Fintype.card (Complete.Edge d ⊕ Y m r) := by rwa [eq]
  have hpf := frobenius_shift _ (Sum.elim (Minus.offset J p) (fun _ => 0)) htop hh
  rwa [eq] at hpf

end Wide

end Lec
