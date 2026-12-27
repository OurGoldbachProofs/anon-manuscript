import ListEdgeColoringPfaffianAndBurnsideSystems.LecAffineRows
import ListEdgeColoringPfaffianAndBurnsideSystems.LecApolar
import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiExtract
import ListEdgeColoringPfaffianAndBurnsideSystems.LecExpansion
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPfaffianDegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec

namespace Minus
variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d))

variable {p : ℕ} [Fact p.Prime]

/-- Count one derivative per edge at the constant consecutive matching.
The remaining row markers are exactly the antidiagonal terms. -/
theorem mixed_moment (hp : p = 2*m+1) (hd : d+1 = 2*m) :
    ((shifted J p).det ^ (p-1)).coeff (Sign.squarefree (Complete.Edge d)) ≠ 0 := by
  rw [← Glynn.formula p, Glynn.extract, transpose_coeff, Glynn.rows]
  simp only [map_prod, map_pow, swapped_row, show p - 1 = 2*m by omega]
  rw [Apolar.mixed (2*m) (Anti.base p) (direction J p) (Anti.coef p (idx J hd))
    (Anti.power (idx J hd)) (expansion J hd p)]
  exact Anti.extracted hp (idx J hd)

theorem pf_unit (hp : p = 2*m+1) (hd : d+1 = 2*m) :
    ((Sign.pfaffian J (ZMod p) (Complete.flags d)) ^ d).coeff
      (Sign.squarefree (Complete.Edge d)) ≠ 0 := by
  have h := mixed_moment J hp hd
  unfold shifted at h
  rw [← RingHom.map_det, Skew.graph_det] at h
  have eq : p - 2 = d := by omega
  have hdeg := pfaffian_degree J (ZMod p) (Complete.flags d)
  have htop : (Sign.pfaffian J (ZMod p) (Complete.flags d) ^ (p-2)).totalDegree ≤
      Fintype.card (Complete.Edge d) := by rwa [eq]
  have hpf := frobenius_shift _ (offset J p) htop h
  rwa [eq] at hpf

end Minus

end Lec
