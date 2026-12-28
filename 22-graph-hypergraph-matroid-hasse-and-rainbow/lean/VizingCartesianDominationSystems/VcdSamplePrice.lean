import VizingCartesianDominationSystems.VcdSampleMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

theorem sample_cost (hd : Dominates (G.boxProd H) D) {S : Finset W} (hs : Limited H 2 S) :
    S.card * gamma G + 4 * (gamma H * price G) ≤ 12 * D.card := by
  let n := S.powerset.card
  let M := ∑ y ∈ S, mass D (ball H y)
  have h := Finset.sum_le_sum (s := S.powerset) fun A _ => cross_price hd A
  simp only [Finset.sum_add_distrib, const_sum, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have i := half_sum S (loadAt (flipSet D))
  change 2 * (∑ A ∈ S.powerset, mass D A) = n * mass D S at i
  have j := congrArg (· * price G) (half_size S)
  have u := sample_mass hs D
  have h1 : S.card * gamma G ≤ M := by
    rw [← const_sum]
    exact Finset.sum_le_sum fun y _ => layer hd y
  have h2 : S.card * price G ≤ mass D S + M := by
    have a := Finset.sum_le_sum (s := S) fun y _ => second hd y
    rw [const_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, const_sum, ← price_eq,
      Nat.mul_add] at a
    exact Nat.le_of_add_le_add_right a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by unfold n; rw [Finset.card_powerset]; exact Nat.pow_pos (by decide))
  unfold n M at *
  linarith only [h,i,j,u,Nat.mul_le_mul_left S.powerset.card h1,
    Nat.mul_le_mul_left S.powerset.card h2]

theorem sample_cap (hd : Dominates (G.boxProd H) D) :
    capacity G 2 * gamma H + 4 * (gamma G * price H) ≤ 12 * D.card := by
  have h := sample_cost (transpose G H hd) (bestLimited G 2).choose_spec.1
  rw [flip_card] at h
  exact h

end VizingCartesianDominationSystems
