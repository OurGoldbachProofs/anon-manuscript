import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeProfile
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [DecidableEq V]

theorem edgeDegree_delete {A : EdgeFamily V} {e : Sym2 V} (he : e ∈ A) (v : V) :
    edgeDegree (A.erase e) v = if v ∈ e then edgeDegree A v - 1 else edgeDegree A v := by
  rw [edgeDegree, Finset.filter_erase]
  by_cases hv : v ∈ e
  · rw [ite_eq_left hv, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he,hv⟩)]
    rfl
  · rw [ite_eq_right hv, Finset.erase_eq_of_notMem (by simp [hv])]
    rfl

theorem edgeDegree_contribution (A : EdgeFamily V) (v : V) (d : ℕ) :
    (∑ e ∈ A, if edgeDegree (A.erase e) v = d then 1 else 0) =
      (A.card - d) * (if edgeDegree A v = d then 1 else 0) +
      (d + 1) * (if edgeDegree A v = d + 1 then 1 else 0) := by
  let I := A.filter (fun e => v ∈ e)
  let J := A.filter (fun e => v ∉ e)
  have hi : I.card = edgeDegree A v := rfl
  have hj : J.card = A.card - edgeDegree A v := by
    have hs : I.card + J.card = A.card := Finset.card_filter_add_card_filter_not _
    omega
  have e₁ : (∑ e ∈ I, if edgeDegree (A.erase e) v = d then 1 else 0) =
      I.card * (if edgeDegree A v = d + 1 then 1 else 0) := by
    apply Finset.sum_const_nat
    intro e he
    obtain ⟨ha,hv⟩ := Finset.mem_filter.mp he
    have hpos := (edgeDegree_pos_iff A v).mpr ⟨e,ha,hv⟩
    rw [edgeDegree_delete ha, ite_eq_left hv]
    split <;> split <;> omega
  have e₂ : (∑ e ∈ J, if edgeDegree (A.erase e) v = d then 1 else 0) =
      J.card * (if edgeDegree A v = d then 1 else 0) := by
    apply Finset.sum_const_nat
    intro e he
    obtain ⟨ha,hv⟩ := Finset.mem_filter.mp he
    rw [edgeDegree_delete ha, ite_eq_right hv]
  rw [← Finset.sum_filter_add_sum_filter_not A (fun e => v ∈ e), e₁, e₂, hi, hj, add_comm]
  simp only [mul_ite, mul_one, mul_zero]
  split <;> split <;> omega

variable [Fintype V]

theorem edgeProfile_recurrence (A : EdgeFamily V) (d : ℕ) :
    (∑ e ∈ A, edgeProfile (A.erase e) d) =
      (A.card - d) * edgeProfile A d + (d + 1) * edgeProfile A (d + 1) := by
  unfold edgeProfile
  rw [Finset.sum_comm]
  simp only [edgeDegree_contribution, Finset.sum_add_distrib, Finset.mul_sum]

theorem edgeProfile_balance {A B : EdgeFamily V} (h : edgePile A = edgePile B) (d : ℕ) :
    (A.card - d) * edgeProfile A d + (d + 1) * edgeProfile A (d + 1) =
      (A.card - d) * edgeProfile B d + (d + 1) * edgeProfile B (d + 1) := by
  have he := edgePile_transfer_nat h (fun U => edgeProfile U d)
    (fun p U => edgeProfile_move p U d)
  rw [edgeProfile_recurrence, edgeProfile_recurrence, ← edgePile_size A B h] at he
  exact he

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

-- The equations at degrees zero and one already exclude a surplus isolated point.
theorem edgeProfile_no_surplus {A B : EdgeFamily V} (h : edgePile A = edgePile B)
    (hm : 4 ≤ A.card) : edgeProfile B 0 ≤ edgeProfile A 0 := by
  by_contra! he
  have h₀ := edgeProfile_balance h 0
  have h₁ := edgeProfile_balance h 1
  rw [show (1 : ℕ) + 1 = 2 by rfl] at h₁
  have h₂ := edgeProfile_bound B 2
  rw [← edgePile_size _ _ h] at h₂
  have hl := Nat.mul_le_mul_left A.card (Nat.succ_le_of_lt he)
  rw [Nat.mul_succ] at hl
  simp only [Nat.sub_zero, Nat.zero_add, one_mul] at h₀
  have ha : edgeProfile B 1 + A.card ≤ edgeProfile A 1 := by omega
  have hb := Nat.mul_le_mul_left (A.card - 1) ha
  rw [Nat.mul_add] at hb
  have hc := Nat.mul_le_mul_right A.card (show 3 ≤ A.card - 1 by omega)
  omega

theorem edgeProfile_isolates {A B : EdgeFamily V} (h : edgePile A = edgePile B)
    (hm : 4 ≤ A.card) : edgeProfile A 0 = edgeProfile B 0 :=
  Nat.le_antisymm (edgeProfile_no_surplus h.symm (hm.trans_eq (edgePile_size A B h)))
    (edgeProfile_no_surplus h hm)

theorem edgeProfile_eq {A B : EdgeFamily V} (h : edgePile A = edgePile B)
    (hm : 4 ≤ A.card) (d : ℕ) : edgeProfile A d = edgeProfile B d := by
  induction d with
  | zero => exact edgeProfile_isolates h hm
  | succ d ih =>
    have he := edgeProfile_balance h d
    rw [ih] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel he)

theorem edgePositive_transfer {A B : EdgeFamily V} (h : edgePile A = edgePile B)
    (hm : 4 ≤ A.card) (hp : ∀ v, 0 < edgeDegree A v) :
    ∀ v, 0 < edgeDegree B v := by
  rw [← edgeProfile_zero_iff, ← edgeProfile_isolates h hm]
  exact (edgeProfile_zero_iff A).mpr hp

end GraphReconstructionDeckAndAlgebraicSystems
