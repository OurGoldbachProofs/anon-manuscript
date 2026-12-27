import Mathlib
import EffectiveUnlikelyIntersections.IterationEscape
import EffectiveUnlikelyIntersections.SmallSections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.FamilyCriteria

variable {T I : Type*}

/-- Unbounded degrees for a wandering point in a varying family. -/
def FunctionFieldGrowth (degree : ℕ → ℕ) : Prop :=
  ∀ M, ∃ n, M < degree n

def CurveComparison (degree : ℕ → ℕ) (embedding : ℕ)
    (u : T → ℕ → ℝ) (H : T → ℝ) : Prop :=
  ∀ n s : ℕ, s * embedding < degree n →
    ∃ C : ℝ, 0 ≤ C ∧ IterationEscape.DegreeWitness u H n s C

def CriticalRigidity (wanders : I → Prop) (flexible : Prop) : Prop :=
  (∀ i, ¬wanders i) → flexible

def ThreeFibres (deg : ℕ → ℕ) (g : ℕ) (fibres : ℕ → Finset T) : Prop :=
  ∀ n, 0 < deg n → 3*deg n + 2 ≤ (fibres n).card + 2*deg n + 2*g

def Specialization (H q : T → ℝ) (a b c : ℝ) : Prop :=
  ∀ t, |q t - a*H t| ≤ b*Real.sqrt (H t) + c

def RankCriterion (q : T → ℝ) (geometric envelope : ℕ) : Prop :=
  ({t | q t = 0}.Infinite ↔ geometric = envelope) ∧
  ((∀ ε : ℝ, 0 < ε → {t | q t < ε}.Infinite) ↔ geometric = envelope)

theorem critical_witness {wanders : I → Prop} {flexible : Prop}
    (rigid : CriticalRigidity wanders flexible) (hf : ¬flexible) :
    ∃ i, wanders i := by
  by_contra! h
  exact hf (rigid h)

theorem find_iteration {deg : ℕ → ℕ} {e : ℕ} {u : T → ℕ → ℝ} {H : T → ℝ}
    (growth : FunctionFieldGrowth deg) (comp : CurveComparison deg e u H)
    (s : ℕ) : ∃ n C, 0 ≤ C ∧ IterationEscape.DegreeWitness u H n s C := by
  obtain ⟨n, big⟩ := growth (s*e)
  exact ⟨n, comp n s big⟩

theorem infinite_specializations [DecidableEq T] {deg : ℕ → ℕ} {g : ℕ}
    {fibres : ℕ → Finset T} {solutions : Set T} (bad : Finset T)
    (growth : FunctionFieldGrowth deg) (hurwitz : ThreeFibres deg g fibres)
    (hit : ∀ n t, t ∈ fibres n → t ∈ bad ∨ t ∈ solutions) : solutions.Infinite := by
  intro fin
  let E := bad ∪ fin.toFinset
  obtain ⟨n, big⟩ := growth (E.card + 2*g)
  have sub : fibres n ⊆ E := by
    intro t ht
    exact Finset.mem_union.mpr ((hit n t ht).imp_right (fun h => fin.mem_toFinset.mpr h))
  have h₁ := Finset.card_le_card sub
  have h₂ := hurwitz n (by omega)
  omega

theorem from_specialization {H q : T → ℝ} {a b c : ℝ}
    (spec : Specialization H q a b c) (ha : 0 < a)
    (t : T) (nonneg : 0 ≤ H t) (zero : q t = 0) :
    Real.sqrt (H t) ≤ 1 ∨ Real.sqrt (H t) ≤ (b + max c 0) / a := by
  apply IterationEscape.square_root_cut ha (Real.sqrt_nonneg _)
  have h := (abs_le.mp (spec t)).1
  rw [zero] at h
  rw [Real.sq_sqrt nonneg]
  linarith only [h]

theorem rank_to_gap {q : T → ℝ} {r s : ℕ} (criterion : RankCriterion q r s) :
    SmallSections.RelativeBogomolov q :=
  fun h => criterion.1.mpr (criterion.2.mp h)

theorem finite_if_no_curve {q : T → ℝ} {r s : ℕ} (criterion : RankCriterion q r s)
    (curve : r ≤ 1) (independent : 2 ≤ s) : {t | q t = 0}.Finite := by
  by_contra h
  have e := criterion.1.mp h
  omega

theorem correspondence_transfer {solutions marked : Set T} {bad : Finset T}
    (many : marked.Infinite) (transfer : ∀ t ∈ marked, t ∉ bad → t ∈ solutions) :
    solutions.Infinite := by
  intro fin
  apply many
  apply (bad.finite_toSet.union fin).subset
  intro t ht
  by_cases hb : t ∈ bad
  · exact Or.inl hb
  exact Or.inr (transfer t ht hb)

end EffectiveUnlikelyIntersections.FamilyCriteria

#print axioms EffectiveUnlikelyIntersections.FamilyCriteria.critical_witness
#print axioms EffectiveUnlikelyIntersections.FamilyCriteria.find_iteration
#print axioms EffectiveUnlikelyIntersections.FamilyCriteria.infinite_specializations
#print axioms EffectiveUnlikelyIntersections.FamilyCriteria.from_specialization
#print axioms EffectiveUnlikelyIntersections.FamilyCriteria.rank_to_gap
#print axioms EffectiveUnlikelyIntersections.FamilyCriteria.finite_if_no_curve
#print axioms EffectiveUnlikelyIntersections.FamilyCriteria.correspondence_transfer
