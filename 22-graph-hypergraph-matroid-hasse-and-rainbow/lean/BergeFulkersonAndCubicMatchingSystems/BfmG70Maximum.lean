import BergeFulkersonAndCubicMatchingSystems.BfmG70Extension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace G70

def hit (m : Fin 4 → ExpandedEdge → Bool) (e : ExpandedEdge) :=
  m 0 e || m 1 e || m 2 e || m 3 e

def coverage (m : Fin 4 → ExpandedEdge → Bool) : Nat :=
  (Finset.univ.filter (fun e => hit m e = true)).card

def Local (m : Fin 4 → ExpandedEdge → Bool) (x : Fin 4 → Fin 256) : Prop :=
  (∀ i, Perfect (Flower.Tri.star graph) (m i)) ∧
  (∀ i e, m i (.inl e) = evalRule (x i) e)

theorem offBit (b n : Nat) :
    Profiles.off b n = if ¬ b.testBit n = true then 1 else 0 := by
  simp only [Profiles.off, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
    Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem coverageEq (m : Fin 4 → ExpandedEdge → Bool) (x : Fin 4 → Fin 256)
    (h : Local m x) : coverage m = Profiles.score (x 0) (x 1) (x 2) (x 3) := by
  let z := Profiles.footprint (x 0) ||| Profiles.footprint (x 1) |||
    Profiles.footprint (x 2) ||| Profiles.footprint (x 3)
  have a (i : Fin 4) := footprintCorrect (x i) (m i) (h.1 i) (h.2 i)
  have hz (e : ExpandedEdge) : Nat.testBit z (cell e).val = hit m e := by
    simp only [hit,z,Nat.testBit_or,a]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun e => hit m e = true)
  rw [Finset.card_univ, edgeCount] at hc
  have hsum := lossCount z
  simp only [offBit,hz,Finset.sum_boole,Nat.cast_id] at hsum
  change coverage m = 315 - Profiles.loss z
  unfold coverage
  omega

theorem ceiling (m : Fin 4 → ExpandedEdge → Bool) (x : Fin 4 → Fin 256)
    (h : Local m x) : coverage m ≤ 299 := by
  rw [coverageEq m x h]
  exact localBarrier.2.2.2.2 m x h.1 h.2

def optimal : Fin 4 → Fin 256 := ![170,204,240,153]

theorem attained : ∃ m, Local m optimal ∧ coverage m = 299 := by
  let m := fun i => Flower.Tri.extendJoin graph (evalRule (optimal i))
  have hp : ∀ i, Flower.Tri.Parity graph.star (evalRule (optimal i)) := by
    unfold Flower.Tri.Parity
    decide +kernel
  have h : Local m optimal := ⟨fun i => Flower.Tri.joinPerfect graph (hp i), fun _ _ => rfl⟩
  exact ⟨m,h,(coverageEq _ _ h).trans Profiles.sharp.2.2.2.2⟩

/-- Finite counterexample to improving the fixed-triple rule.
The unrestricted graph even has a three-cover. -/
theorem exactBarrier :
    Maz.Simple (Flower.Tri.inflate graph) ∧ Maz.Bridgeless (Flower.Tri.inflate graph) ∧
    Flower.Tri.ClawFree (Flower.Tri.inflate graph) ∧ Fintype.card ExpandedEdge = 315 ∧
    Cover 3 (Flower.Tri.inflate graph).star ∧
    (∀ m x, Local m x → coverage m ≤ 299) ∧ (∃ m x, Local m x ∧ coverage m = 299) := by
  obtain ⟨m,h,c⟩ := attained
  exact ⟨localBarrier.1,localBarrier.2.1,localBarrier.2.2.1,edgeCount,unrestrictedCover,
    ceiling,m,optimal,h,c⟩

def pairSize (i j : Fin 3) :=
  (Finset.univ.filter (fun e => input i e = true ∧ input j e = true)).card

def commonSize :=
  (Finset.univ.filter (fun e => input 0 e = true ∧ input 1 e = true ∧ input 2 e = true)).card

theorem tightInputs : (∀ i, Perfect graph.star (input i)) ∧
    (∀ i j, i ≠ j → pairSize i j = 7) ∧ commonSize = 1 ∧ Fintype.card (Fin 105) = 105 := by
  refine ⟨threeInputs, ?_⟩
  decide +kernel

end G70

end Bfm
