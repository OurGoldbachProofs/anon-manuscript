import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistTutte
import Mathlib.Data.Fin.Tuple.Basic
import GraphReconstructionDeckAndAlgebraicSystems.GrdTwistDeck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {E : Type} {n : ℕ}

-- Inserting an isolated vertex doubles the number of compatible binary colors.
def twistExtendFlat (v : Fin (n + 1)) (g : E → Fin (n + 1) × Fin (n + 1))
    (h : E → Fin n × Fin n) (s : Finset E)
    (hs : ∀ i ∈ s, g i = (v.succAbove (h i).1, v.succAbove (h i).2)) :
    (Bool × {f : Fin n → Bool // TwistFlat h s f}) ≃
    {f : Fin (n + 1) → Bool // TwistFlat g s f} := by
  let p := Fin.insertNthEquiv (fun _ : Fin (n + 1) => Bool) v
  let e : (Bool × {f : Fin n → Bool // TwistFlat h s f}) ≃
      {z : Bool × (Fin n → Bool) // TwistFlat h s z.2} :=
    ⟨fun z => ⟨(z.1, z.2.val), z.2.property⟩, fun z => (z.val.1, ⟨z.val.2, z.property⟩),
      fun _ => rfl, fun _ => rfl⟩
  apply e.trans
  apply p.subtypeEquiv
  intro z
  change TwistFlat h s z.2 ↔ TwistFlat g s (Fin.insertNth (α := fun _ => Bool) v z.1 z.2)
  constructor
  · intro f i hi
    rw [hs i hi]
    simpa only [Fin.insertNth_apply_succAbove] using f i hi
  · intro f i hi
    have he := f i hi
    rw [hs i hi] at he
    simpa only [Fin.insertNth_apply_succAbove] using he

theorem twistIsolateRank (v : Fin (n + 1)) (g : E → Fin (n + 1) × Fin (n + 1))
    (h : E → Fin n × Fin n) (s : Finset E)
    (hs : ∀ i ∈ s, g i = (v.succAbove (h i).1, v.succAbove (h i).2)) :
    twistRank g s = twistRank h s := by
  have eq := Nat.card_congr (twistExtendFlat v g h s hs)
  rw [Nat.card_prod, twistFlatCount, twistFlatCount, show Nat.card Bool = 2 by
    simp [Nat.card_eq_fintype_card], mul_comm, ← pow_succ] at eq
  have ec := Nat.pow_right_injective (a := 2) (by decide) eq
  simp [twistRank, ← ec, Nat.card_eq_fintype_card]

theorem twistIsolateTutte (v : Fin (n + 1)) (g : E → Fin (n + 1) × Fin (n + 1))
    (h : E → Fin n × Fin n) (s : Finset E)
    (hs : ∀ i ∈ s, g i = (v.succAbove (h i).1, v.succAbove (h i).2)) :
    twistTutte g s = twistTutte h s := by
  unfold twistTutte twistEval
  apply Finset.sum_congr rfl
  intro a ha
  rw [twistIsolateRank v g h s hs, twistIsolateRank v g h a
    (fun i hi => hs i (Finset.mem_powerset.mp ha hi))]

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

-- Relabel the surviving vertices in increasing order. The fallback value
-- never occurs at the endpoint of a retained edge.
def twistForget (v w : Fin 14) : Fin 13 :=
  if h : w.val < v.val then ⟨w.val, by omega⟩ else ⟨w.val - 1, by omega⟩

def twistDeletedEnds (b : Bool) (v : Fin 14) (e : Fin 18) : Fin 13 × Fin 13 :=
  (twistForget v (twistEnds b e).1, twistForget v (twistEnds b e).2)

theorem twistForgetLift :
    ∀ v w : Fin 14, w ≠ v → v.succAbove (twistForget v w) = w := by
  decide +kernel

theorem twistLiftEdge (b : Bool) (v : Fin 14) (e : Fin 18)
    (he : e ∈ twistActive b v.castSucc) :
    twistEnds b e =
      (v.succAbove (twistDeletedEnds b v e).1, v.succAbove (twistDeletedEnds b v e).2) := by
  have H := (Finset.mem_filter.mp he).2
  simp [twistKeep] at H
  have h₁ : (twistEnds b e).1 ≠ v := fun h => H.1 (congrArg Fin.val h.symm)
  have h₂ : (twistEnds b e).2 ≠ v := fun h => H.2 (congrArg Fin.val h.symm)
  simp only [twistDeletedEnds, twistForgetLift _ _ h₁, twistForgetLift _ _ h₂]

theorem twistTutteDeleted (v : Fin 14) :
    twistTutte (twistDeletedEnds false v) (twistActive false v.castSucc) =
      twistTutte (twistDeletedEnds true v) (twistActive true v.castSucc) := by
  rw [← twistIsolateTutte _ _ _ _ (twistLiftEdge false v),
      ← twistIsolateTutte _ _ _ _ (twistLiftEdge true v)]
  exact twistTutteCard v.castSucc

theorem twistSimpleIndices : ∀ b e, (twistEnds b e).1 < (twistEnds b e).2 ∧
    ∀ j, twistEnds b e = twistEnds b j → e = j := by
  decide +kernel

end GraphReconstructionDeckAndAlgebraicSystems
