import GraphReconstructionDeckAndAlgebraicSystems.GrdIndependent
import GraphReconstructionDeckAndAlgebraicSystems.GrdCopies

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V I : Type} [Fintype V] [Fintype I]

def OrderedParts (G : SimpleGraph V) (I : Type) [Fintype I] [DecidableEq V]
    (T : I → Finset V) : Prop :=
  Finset.univ.biUnion T = Finset.univ ∧ (∑ i, (T i).card) = Fintype.card V ∧
    ∀ i, IndependentPart G (T i)

def profile (T : I → Finset V) (i : I) : Fin (Fintype.card V + 1) :=
  ⟨(T i).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

variable [DecidableEq V] [DecidableEq I]

theorem profileTotal (G : SimpleGraph V) :
    Nat.card {T // OrderedParts G I T} =
      ∑ u : I → Fin (Fintype.card V + 1),
        if (∑ i, (u i).val) = Fintype.card V then
          coverWeight (fun i => stableWeight (u i).val) G Finset.univ else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  unfold coverWeight
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro T _
  rw [Finset.sum_eq_single_of_mem (profile T) (Finset.mem_univ _)]
  · simp only [profile, stableWeight, true_and, Finset.prod_boole, Finset.mem_univ,
      forall_true_left, OrderedParts]
    by_cases hu : Finset.univ.biUnion T = Finset.univ
    · by_cases hc : (∑ i, (T i).card) = Fintype.card V <;> simp [hu, hc]
    · simp [hu]
  · intro u _ hu
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have e : (T i).card ≠ (u i).val := fun he => hi (Fin.ext he.symm)
    have t := Finset.prod_eq_zero (s := Finset.univ)
      (f := fun j => stableWeight (u j).val G (T j)) (Finset.mem_univ i)
      (by simp [stableWeight, e])
    simp [t]

theorem orderedRecovery {G H : SimpleGraph V} (hn : 3 ≤ Fintype.card V)
    (h : SameVDeck G H) (I : Type) [Fintype I] [DecidableEq I] :
    Nat.card {T // OrderedParts G I T} = Nat.card {T // OrderedParts H I T} := by
  rw [profileTotal, profileTotal]
  apply Finset.sum_congr rfl
  intro u _
  exact if_congr Iff.rfl (kocayLemma h _ (fun _ => stableLocal _) (fun _ => stableWhole hn h _)) rfl

end GraphReconstructionDeckAndAlgebraicSystems
