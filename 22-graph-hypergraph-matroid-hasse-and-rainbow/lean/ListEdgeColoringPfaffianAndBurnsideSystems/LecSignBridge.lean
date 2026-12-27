import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignBlocks
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignPaint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E B : Type} {d : ℕ} [Fintype V] [Fintype E] [Fintype B] [DecidableEq E]
  [DecidableEq V] (J : (B × Bool) ≃ V)

def flagSign (I : Flags E V d) : ℤˣ :=
  Equiv.Perm.sign ((template J (fixedOrder J I)).trans I)

/-- Half-edge sign comparison. This step uses both flags of each edge together. -/
theorem vertexSign_eq {I : Flags E V d} {c : E → Fin d} (h : Proper I c) :
    vertexSign h = flagSign J I * ∏ a, pfSign J (perfect_fiber h a) := by
  have he := congrArg Equiv.Perm.sign (blocks J h)
  change Equiv.Perm.sign (((template J (ordering J h)).trans I).trans
    (Equiv.prodCongrRight (localPerm h))) = _ at he
  rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_prodCongrRight,
    edge_order_sign J I _ (fixedOrder J I), Equiv.Perm.sign_prodCongrLeft] at he
  change vertexSign h * flagSign J I = ∏ a, pfSign J (perfect_fiber h a) at he
  rw [← he, mul_left_comm, Int.units_mul_self, mul_one]

def ordered (I : Flags E V d) : ℚ :=
  ∑ c : {c // Proper I c}, unitQ (∏ a, pfSign J (perfect_fiber c.property a))

def orientation (I : Flags E V d) : ℤˣ :=
  parity d ^ Fintype.card B * flagSign J I

theorem coefficient_ordered (I : Flags E V d) (hd : 0 < d) :
    (linePoly I).coeff (profile E d) = unitQ (orientation J I) * ordered J I := by
  rw [line_coefficient J I hd, orientation, map_mul, mul_assoc, ordered]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [vertexSign_eq J c.property, map_mul]

theorem paint_ordered (I : Flags E V d) (hd : 0 < d) (hc : ordered J I ≠ 0) :
    Paintable (adjacent I) (fun _ => d) := by
  have hp : (linePoly I).coeff (profile E d) ≠ 0 := by
    rw [coefficient_ordered J I hd]
    refine mul_ne_zero ?_ hc
    intro h
    have hs := unitQ_sq (orientation J I)
    rw [h] at hs
    norm_num at hs
  exact Lec.Poly.schauz_budget hp (conflict_vanish I) (fun e => by rw [profile_apply]; omega)

end Lec.Sign

