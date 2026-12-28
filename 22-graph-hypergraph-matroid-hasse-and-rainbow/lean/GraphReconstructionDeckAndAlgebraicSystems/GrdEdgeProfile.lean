import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeDeck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [DecidableEq V]

def edgeDegree (A : EdgeFamily V) (v : V) : ℕ := (A.filter fun e => v ∈ e).card

theorem edgeDegree_le (A : EdgeFamily V) (v : V) : edgeDegree A v ≤ A.card :=
  Finset.card_filter_le _ _

theorem edgeDegree_pos_iff (A : EdgeFamily V) (v : V) :
    0 < edgeDegree A v ↔ ∃ e ∈ A, v ∈ e := by
  simp [edgeDegree, Finset.card_pos, Finset.Nonempty]

theorem edgeDegree_move (p : Equiv.Perm V) (A : EdgeFamily V) (v : V) :
    edgeDegree (edgeMove p A) (p v) = edgeDegree A v := by
  rw [edgeDegree, edgeMove, Finset.filter_map, Finset.card_map, edgeDegree]
  congr 1
  apply Finset.filter_congr
  intro e _
  change p v ∈ Sym2.map p e ↔ _
  simp [Sym2.mem_map]

variable [Fintype V]

def edgeProfile (A : EdgeFamily V) (d : ℕ) : ℕ :=
  ∑ v : V, if edgeDegree A v = d then 1 else 0

theorem edgeProfile_move (p : Equiv.Perm V) (A : EdgeFamily V) (d : ℕ) :
    edgeProfile (edgeMove p A) d = edgeProfile A d := by
  unfold edgeProfile
  rw [← Equiv.sum_comp p]
  simp only [edgeDegree_move]

theorem edgeDegree_budget (A : EdgeFamily V) :
    (∑ v, edgeDegree A v) ≤ 2 * A.card := by
  simp only [edgeDegree, Finset.card_filter]
  rw [Finset.sum_comm, Nat.mul_comm]
  conv_rhs => rw [← Finset.sum_const_nat (s := A) (f := fun _ => 2) (by intros; rfl)]
  apply Finset.sum_le_sum
  intro e _
  rw [Finset.sum_boole, Nat.cast_id]
  have h : Finset.univ.filter (fun v => v ∈ e) = e.toFinset := by ext; simp
  rw [h]
  induction e using Sym2.ind with
  | _ a b =>
    have he : s(a,b).toFinset = ({a,b} : Finset V) := by ext; simp
    rw [he]
    exact (Finset.card_insert_le _ _).trans (by simp)

theorem edgeProfile_bound (A : EdgeFamily V) (d : ℕ) :
    d * edgeProfile A d ≤ 2 * A.card := by
  refine le_trans ?_ (edgeDegree_budget A)
  rw [edgeProfile, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  split
  · simp_all
  · simp

theorem edgeProfile_zero_iff (A : EdgeFamily V) :
    edgeProfile A 0 = 0 ↔ ∀ v : V, 0 < edgeDegree A v := by
  simp [edgeProfile, Nat.pos_iff_ne_zero]

end GraphReconstructionDeckAndAlgebraicSystems
