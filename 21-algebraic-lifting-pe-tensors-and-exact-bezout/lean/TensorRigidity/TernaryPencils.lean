import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.TernaryPencils
open Finset

theorem residual_incidence {P H : Type} (pts : Finset P) (slices : Finset H)
    (wt : P → ℕ) (incident : P → H → ℕ) (e m : ℕ)
    (hcount : slices.card = 3*m) (hm : 0 < m)
    (hdeg : ∀ h ∈ slices, (∑ p ∈ pts, wt p * incident p h) ≤ e)
    (hf : ∀ p ∈ pts, (∑ h ∈ slices, incident p h) = m) :
    (∑ p ∈ pts, wt p) ≤ 3*e := by
  have hh : (∑ p ∈ pts, wt p)*m ≤ (3*e)*m := by
    calc
      _ = ∑ p ∈ pts, wt p * m := sum_mul _ _ _
      _ = ∑ p ∈ pts, ∑ h ∈ slices, wt p * incident p h := by
        apply sum_congr rfl
        intro p hp
        rw [← mul_sum, hf p hp]
      _ = ∑ h ∈ slices, ∑ p ∈ pts, wt p * incident p h := sum_comm
      _ ≤ ∑ _h ∈ slices, e := sum_le_sum hdeg
      _ = (3*e)*m := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, hcount]; ring
  exact Nat.le_of_mul_le_mul_right hh hm

theorem disjoint_count {α β : Type} [DecidableEq β]
    (idx : Finset α) (pack : α → Finset β) (ambient : Finset β)
    (hd : (idx : Set α).PairwiseDisjoint pack)
    (hc : ∀ i ∈ idx, (pack i).card = 8)
    (hi : ∀ i ∈ idx, pack i ⊆ ambient) :
    idx.card*8 ≤ ambient.card := by
  calc
    _ = ∑ _i ∈ idx, 8 := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = ∑ i ∈ idx, (pack i).card := sum_congr rfl (fun i h => (hc i h).symm)
    _ = (idx.biUnion pack).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr hi)

theorem rank_of_pair {joint output loss : ℕ}
    (hj : 3+3 ≤ joint+1) (hl : loss ≤ 1) (ho : joint ≤ output + loss) :
    4 ≤ output := by omega

theorem six_space {s pts : ℕ} (hh : (s-1)*8 ≤ 3^4-1)
    (h : pts ≤ 3*35+s) : 1+2*pts ≤ 233 := by omega

theorem five_space {s pts : ℕ} (hh : s ≤ 2) (h : pts ≤ 3*20+s) :
    1+2*pts ≤ 125 := by omega

theorem three_circuit (m : ℕ) (hm : 4 ≤ m) :
    8+16*(m-3) ≤ 2*m*(m-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  cases k with
  | zero => decide
  | succ k =>
    rw [show 4+Nat.succ k-3 = k+2 by omega, show 4+Nat.succ k-1 = k+4 by omega]
    have eq : 2*(4+Nat.succ k)*(k+4) = 8+16*(k+2)+2*k*(k+1) := by
      rw [Nat.succ_eq_add_one]
      ring
    rw [eq]
    exact Nat.le_add_right _ _

theorem four_circuit (m : ℕ) (hm : 4 ≤ m) : 16 ≤ 2*m*(m-1) := by
  apply Nat.le_trans (m := 2*4*3) (by decide)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (by omega)

theorem active_budget (s t j excess : ℕ)
    (he : excess ≤ 4*t) :
    3 + 6*s + 8*t + 8*j + excess ≤ 3 + 6*s + 12*t + 8*j := by omega

theorem two_lifts (u v w : ℕ)
    (hu : u ≤ 2) (hv : v ≤ 2) (hw : w ≤ 2)
    (h : u = 2 → v = 2 → w = 2 → False) : u+v+w ≤ 5 := by
  by_cases hc : u+v+w ≤ 5
  · exact hc
  · exact (h (by omega) (by omega) (by omega)).elim

end TensorRigidity.TernaryPencils
