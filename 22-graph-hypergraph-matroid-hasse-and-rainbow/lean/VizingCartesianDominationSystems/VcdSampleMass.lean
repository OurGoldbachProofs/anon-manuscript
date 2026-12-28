import VizingCartesianDominationSystems.VcdHalfSample
import VizingCartesianDominationSystems.VcdTariffCost

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

omit [Fintype W] in
theorem sample_near {S : Finset W} (hs : Limited H 2 S) (x : W) :
    3 * S.powerset.card * (traceNear H S x).card ≤
      8 * (select S.powerset (fun A => Hits H A x)).card := by
  let T := traceNear H S x
  have sub : T ⊆ S := sub_select _ _
  have h := sample_empty S T sub
  have he : select S.powerset (fun A => ¬ ∃ y ∈ A, y ∈ T) =
      select S.powerset (fun A => ¬ Hits H A x) := by
    ext A
    simp only [selected, Hits, T, traceNear, Finset.mem_powerset, Finset.subset_iff]
    grind
  rw [he] at h
  have hi := split_card S.powerset (fun A => Hits H A x)
  have ht : T.card ≤ 2 := hs x
  change 3 * S.powerset.card * T.card ≤ _
  rcases show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega with z|z|z <;>
    rw [z] at h ⊢ <;> norm_num at h hi ⊢ <;> omega

theorem sample_mass {S : Finset W} (hs : Limited H 2 S) (D : Finset (V × W)) :
    3 * S.powerset.card * (∑ y ∈ S, mass D (ball H y)) ≤
      8 * (∑ A ∈ S.powerset, mass D (cloud H A)) := by
  unfold mass cloud
  rw [sum_select S.powerset Finset.univ (Hits H), count_incidence,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 8]
  exact Nat.mul_le_mul_right _ (sample_near hs x)

end VizingCartesianDominationSystems
