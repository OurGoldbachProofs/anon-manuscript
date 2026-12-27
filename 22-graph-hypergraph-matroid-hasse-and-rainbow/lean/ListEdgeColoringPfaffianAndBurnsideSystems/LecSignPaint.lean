import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignLocal
import ListEdgeColoringPfaffianAndBurnsideSystems.LecPolySchauz

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E B : Type} {d : ℕ} [Fintype V] [Fintype E] [Fintype B] [DecidableEq E]
variable (J : (B × Bool) ≃ V)

include J in
theorem paint_vertexSign (I : Flags E V d) (hd : 0 < d)
    (hc : (∑ c : {c // Proper I c}, unitQ (vertexSign c.property)) ≠ 0) :
    Paintable (adjacent I) (fun _ => d) := by
  have hp : (linePoly I).coeff (profile E d) ≠ 0 := by
    rw [line_coefficient J I hd]
    refine mul_ne_zero ?_ hc
    intro h
    have hs := unitQ_sq (parity d ^ Fintype.card B)
    rw [h] at hs
    norm_num at hs
  exact Lec.Poly.schauz_budget hp (conflict_vanish I) (fun e => by rw [profile_apply]; omega)

end Lec.Sign

