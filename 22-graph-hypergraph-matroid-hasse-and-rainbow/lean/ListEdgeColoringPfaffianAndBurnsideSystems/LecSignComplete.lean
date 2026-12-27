import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignUnordered
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignPfaffian
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSignBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Sign


variable {V E B : Type} {d : ℕ} [Fintype E] [DecidableEq E]
  [Fintype V] [DecidableEq V] [Fintype B] (J : (B × Bool) ≃ V) (I : Flags E V d)

theorem pfaffian_ordered :
    (pfaffian J ℚ I ^ d).coeff (squarefree E) = ordered J I := by
  rw [pfaffian_coeff, ordered]
  exact (Fintype.sum_equiv (colorsEquiv I) _ _ (fun _ => rfl)).symm

theorem line_pfaffian (hd : 0 < d) :
    (linePoly I).coeff (profile E d) =
      unitQ (orientation J I) * (pfaffian J ℚ I ^ d).coeff (squarefree E) := by
  rw [pfaffian_ordered, coefficient_ordered J I hd]

def signedCount : ℤ :=
  ∑ S : Factors I, ∏ m ∈ S.val, (pfSign J m.property : ℤ)

variable [Nonempty V]

theorem pfaffian_count (R : Type) [CommRing R] :
    (pfaffian J R I ^ d).coeff (squarefree E) = (d.factorial : R) * signedCount J I := by
  rw [pfaffian, matching_coeff, sum_labels (I := I) (fun m => signIn R (pfSign J m.property)),
    signedCount, Int.cast_sum]
  simp only [Int.cast_prod]
  rfl

theorem signed_bridge (hd : 0 < d) :
    (linePoly I).coeff (profile E d) =
      unitQ (orientation J I) * ((d.factorial : ℚ) * signedCount J I) := by
  rw [line_pfaffian J I hd, pfaffian_count]

theorem paint_signed (hd : 0 < d) (hs : signedCount J I ≠ 0) :
    Paintable (adjacent I) (fun _ => d) := by
  apply paint_ordered J I hd
  rw [← pfaffian_ordered, pfaffian_count]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Int.cast_ne_zero.mpr hs)

theorem paint_pfaffian {R : Type} [CommRing R] (hd : 0 < d)
    (hs : (pfaffian J R I ^ d).coeff (squarefree E) ≠ 0) :
    Paintable (adjacent I) (fun _ => d) := by
  apply paint_signed J I hd
  intro h
  exact hs (by rw [pfaffian_count, h, Int.cast_zero, mul_zero])

end Lec.Sign

