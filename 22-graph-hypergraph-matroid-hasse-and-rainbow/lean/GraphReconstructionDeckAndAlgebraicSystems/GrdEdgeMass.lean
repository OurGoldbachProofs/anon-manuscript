import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeParity
import Mathlib.Algebra.Order.Ring.Abs
import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeSymmetries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem edgeSlice_nonneg (S T A : EdgeFamily V) : 0 ≤ edgeSlice S T A := by
  unfold edgeSlice
  split <;> decide

theorem edgeSlices_nonneg (A S T : EdgeFamily V) : 0 ≤ edgeSlices A S T :=
  Finset.sum_nonneg fun _ _ => edgeSlice_nonneg _ _ _

omit [Fintype V] in
theorem edgeSlice_mass (S A : EdgeFamily V) :
    (∑ T ∈ S.powerset, edgeSlice S T A) = 1 := by
  simpa only [edgeSlice, Finset.mem_powerset, Finset.inter_subset_right, ↓reduceIte] using
    Finset.sum_ite_eq S.powerset (A ∩ S) (fun _ => (1 : ℤ))

theorem edgeSlices_mass (A S : EdgeFamily V) :
    (∑ T ∈ S.powerset, edgeSlices A S T) = (Fintype.card V).factorial := by
  unfold edgeSlices
  rw [Finset.sum_comm]
  simp [edgeSlice_mass, Fintype.card_perm]

theorem edgeSlice_floor {G H : SimpleGraph V} (h : SameEDeck G H)
    (hn : ¬ Nonempty (G ≃g H)) {T : EdgeFamily V} (ht : T ⊆ edgeFamily G) :
    (edgeAutCount (edgeFamily G) : ℤ) ≤
      edgeSlices (edgeFamily G) (edgeFamily G) T + edgeSlices (edgeFamily H) (edgeFamily G) T := by
  have hnorm : |edgeSlices (edgeFamily G) (edgeFamily G) T -
      edgeSlices (edgeFamily H) (edgeFamily G) T| ≤
      edgeSlices (edgeFamily G) (edgeFamily G) T + edgeSlices (edgeFamily H) (edgeFamily G) T := by
    rw [abs_sub_le_iff]
    have hp := edgeSlices_nonneg (edgeFamily H) (edgeFamily G) T
    have hq := edgeSlices_nonneg (edgeFamily G) (edgeFamily G) T
    omega
  rw [edgeParity h hn ht, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Int.natCast_nonneg _)] at hnorm
  exact hnorm

theorem edgeAut_obstruction {G H : SimpleGraph V} (h : SameEDeck G H)
    (hn : ¬ Nonempty (G ≃g H)) :
    2 ^ (edgeFamily G).card * edgeAutCount (edgeFamily G) ≤
      2 * (Fintype.card V).factorial := by
  have hsum := Finset.sum_le_sum (s := (edgeFamily G).powerset)
    (fun _ hT => edgeSlice_floor h hn (Finset.mem_powerset.mp hT))
  rw [Finset.sum_add_distrib, edgeSlices_mass, edgeSlices_mass, ← two_mul, Finset.sum_const,
    nsmul_eq_mul, Finset.card_powerset] at hsum
  exact_mod_cast hsum

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeMuller_refined (G : SimpleGraph V)
    (ht : (Fintype.card V).factorial <
      2 ^ ((edgeFamily G).card - 1) * Nat.card (G ≃g G)) :
    EdgeReconstructible G := by
  rw [← edgeAutCount_eq] at ht
  intro H h
  by_contra hn
  have hc := edgeAut_obstruction h hn
  cases hcard : (edgeFamily G).card with
  | zero =>
    rw [hcard, Nat.zero_sub, pow_zero, one_mul] at ht
    exact (edgeAutCount_le _).not_gt ht
  | succ m =>
    rw [hcard, Nat.succ_sub_one] at ht
    rw [hcard, pow_succ', mul_assoc] at hc
    exact (Nat.not_le_of_lt ((Nat.mul_lt_mul_left (by decide : 0 < 2)).mpr ht)) hc

theorem edgeMuller_lower (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ edgeAutCount (edgeFamily G))
    (ht : (Fintype.card V).factorial < 2 ^ ((edgeFamily G).card - 1) * k) :
    EdgeReconstructible G := by
  apply edgeMuller_refined
  rw [← edgeAutCount_eq]
  exact ht.trans_le (Nat.mul_le_mul_left _ hk)

theorem edgeMuller (G : SimpleGraph V)
    (ht : (Fintype.card V).factorial < 2 ^ ((edgeFamily G).card - 1)) :
    EdgeReconstructible G := by
  exact edgeMuller_lower G (k := 1) (edgeAutCount_pos _) (by rwa [mul_one])

theorem edgeMuller_action {X : Type} [Fintype X] (G : SimpleGraph V)
    (f : X → Equiv.Perm V) (hi : Function.Injective f)
    (hf : ∀ x a b, G.Adj (f x a) (f x b) ↔ G.Adj a b)
    (ht : (Fintype.card V).factorial < 2 ^ ((edgeFamily G).card - 1) * Fintype.card X) :
    EdgeReconstructible G := edgeMuller_lower G (edgeAutCount_lower G f hi hf) ht

end GraphReconstructionDeckAndAlgebraicSystems
