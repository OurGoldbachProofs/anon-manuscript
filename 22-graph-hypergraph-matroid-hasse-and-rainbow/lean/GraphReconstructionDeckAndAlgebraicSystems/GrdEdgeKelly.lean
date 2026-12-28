import GraphReconstructionDeckAndAlgebraicSystems.GrdEdgeDeck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [DecidableEq V]

def edgeHit (U A : EdgeFamily V) : ℤ := if U ⊆ A then 1 else 0

theorem edgeHit_of_oversize {U A : EdgeFamily V} (h : A.card < U.card) :
    edgeHit U A = 0 := ite_eq_right (fun ha => (Nat.not_le_of_lt h) (Finset.card_le_card ha))

theorem edgeKellyRaw (A U : EdgeFamily V) :
    (∑ e ∈ A, edgeHit U (A.erase e)) = ((A.card : ℤ) - U.card) * edgeHit U A := by
  by_cases h : U ⊆ A
  · have E (e : Sym2 V) : U ⊆ A.erase e ↔ e ∉ U := by
      rw [Finset.subset_erase, and_iff_right h]
    have hset : A.filter (fun e => e ∉ U) = A \ U := by ext; simp
    simp only [edgeHit, E, ite_eq_left h, mul_one, Finset.sum_boole, hset,
      Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)]
  · have E (e : Sym2 V) : ¬ U ⊆ A.erase e := fun he => h (he.trans (Finset.erase_subset _ _))
    simp [edgeHit, h, E]

variable [Fintype V]

def edgeHits (A U : EdgeFamily V) : ℤ := ∑ p : Equiv.Perm V, edgeHit U (edgeMove p A)

theorem edgeKelly (A U : EdgeFamily V) :
    (∑ p : Equiv.Perm V, ∑ e ∈ edgeMove p A, edgeHit U ((edgeMove p A).erase e)) =
      ((A.card : ℤ) - U.card) * edgeHits A U := by
  simp only [edgeKellyRaw, edgeMove_size, edgeHits, Finset.mul_sum]

theorem edgeHits_eq {A B : EdgeFamily V} (h : edgePile A = edgePile B)
    {U : EdgeFamily V} (hu : U.card < A.card) : edgeHits A U = edgeHits B U := by
  have he := edgePile_transfer h (edgeHit U)
  rw [edgeKelly, edgeKelly, ← edgePile_size _ _ h] at he
  exact mul_left_cancel₀ (sub_ne_zero.mpr (by omega)) he

theorem edgeHits_zero {A U : EdgeFamily V} (hu : A.card < U.card) : edgeHits A U = 0 := by
  exact Finset.sum_eq_zero fun p _ => edgeHit_of_oversize (by rwa [edgeMove_size])

end GraphReconstructionDeckAndAlgebraicSystems
