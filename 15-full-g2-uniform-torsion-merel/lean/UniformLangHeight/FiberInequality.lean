import Mathlib
import UniformLangHeight.TranslateIntersection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.FiberInequality

variable {X : Type*} {m : ℕ}

/-- The inequality with empty divisor, restricted to one fiber off the
exceptional set and the zeros of the chosen canonical section. -/
def EmptyBoundary (R : Set X) (bad : Set (Fin m → X)) (can disc ample : (Fin m → X) → ℝ)
    (ε C : ℝ) : Prop :=
  ∀ t, (∀ i, t i ∈ R) → t ∉ bad → can t ≤ disc t + ε * ample t + C

/-- A uniform bound for the field of the entire tuple. The coefficient
is fixed before the length of the tuple is chosen. -/
def GeneratedField (R : Set X) (q : X → ℝ) (disc : (Fin m → X) → ℝ) (d H : ℝ) : Prop :=
  ∀ t, (∀ i, t i ∈ R ∧ q (t i) ≤ H) → disc t ≤ d*H

def SectionBound (bad : Set (Fin m → X)) (can : (Fin m → X) → ℝ)
    (d H : ℝ) : Prop := ∀ t, t ∉ bad → (d+2)*(H-1) ≤ can t

def ChartBound (R : Set X) (bad : Set (Fin m → X)) (q : X → ℝ)
    (ample : (Fin m → X) → ℝ) (ε H : ℝ) : Prop :=
  ∀ t, t ∉ bad → (∀ i, t i ∈ R ∧ q (t i) ≤ H) → ε*ample t ≤ H

theorem forceException {R : Set X} {bad : Set (Fin m → X)} {q : X → ℝ}
    {can disc ample : (Fin m → X) → ℝ} {ε C d H : ℝ}
    (hv : EmptyBoundary R bad can disc ample ε C) (hd : GeneratedField R q disc d H)
    (hk : SectionBound bad can d H) (ha : ChartBound R bad q ample ε H)
    (hh : d+2+C < H) (t : Fin m → X) (ht : ∀ i, t i ∈ R ∧ q (t i) ≤ H) : t ∈ bad := by
  by_contra h
  linarith only [hv t (fun i => (ht i).1) h, hd t ht, hk t h, ha t h ht, hh]

def line (y : Fin m → X) (i : Fin m) (x : X) (j : Fin m) : X :=
  if j = i then x else y j

/-- A rectangle inside a proper locus already satisfies one proper
one-variable condition of the same degree. No density assumption. -/
theorem properSlice {S : Set X} {Z : Set (Fin m → X)}
    (hz : Z ≠ Set.univ) (h : ∀ t, (∀ i, t i ∈ S) → t ∈ Z) :
    ∃ (y : Fin m → X) (i : Fin m), line y i ⁻¹' Z ≠ Set.univ ∧ S ⊆ line y i ⁻¹' Z := by
  by_contra! hn
  have inductionStep (r : ℕ) :
      ∀ t : Fin m → X, (∀ i, r ≤ i.val → t i ∈ S) → t ∈ Z := by
    induction r with
    | zero =>
      intro t ht
      exact h t fun i => ht i (Nat.zero_le _)
    | succ r ih =>
      intro t ht
      by_cases hr : r < m
      · let i : Fin m := ⟨r,hr⟩
        have hs : S ⊆ line t i ⁻¹' Z := by
          intro x hx
          apply ih
          intro j hj
          by_cases he : j = i
          · simpa [line,he] using hx
          · have hne : j.val ≠ r := fun e => he (Fin.ext e)
            simpa [line,he] using ht j (lt_of_le_of_ne hj (Ne.symm hne))
        have ht' : line t i ⁻¹' Z = Set.univ := by
          by_contra hne
          exact hn t i hne hs
        have hm : line t i (t i) ∈ Z := Set.eq_univ_iff_forall.mp ht' (t i)
        have he : line t i (t i) = t := by
          funext j
          by_cases hj : j = i <;> simp [line,hj]
        exact he ▸ hm
      · exact ih t fun j hj => (hr (lt_of_le_of_lt hj j.isLt)).elim
  exact hz (Set.eq_univ_of_forall fun t => inductionStep m t fun i hi =>
    (Nat.not_le.mpr i.isLt hi).elim)

def ProperCuts {G : Type*} [AddCommGroup G] (Z : Set (Fin m → G)) (b : ℕ) : Prop :=
  Z ≠ Set.univ ∧ ∀ y i, TranslateIntersection.BoundedCuts (line y i ⁻¹' Z) b

theorem fiberConcentration {G : Type*} [AddCommGroup G] (R : AddSubgroup G) {bad : Set (Fin m → G)}
    {q : G → ℝ} {can disc ample : (Fin m → G) → ℝ} {ε C d H h : ℝ} {b : ℕ}
    (hv : EmptyBoundary R bad can disc ample ε C) (hd : GeneratedField R q disc d H)
    (hk : SectionBound bad can d H) (ha : ChartBound R bad q ample ε H)
    (hh : d+2+C < H) (hc : ProperCuts bad b) (hq : TranslateIntersection.QuadraticBound q)
    (hh' : 0 ≤ h) (hb : 4^b*h ≤ H) :
    ∃ (y : Fin m → G) (i : Fin m) (n : ℕ), n ≤ b ∧
      let W := TranslateIntersection.core {s | s ∈ R ∧ q s ≤ h} (line y i ⁻¹' bad) n
      0 ∈ W ∧ TranslateIntersection.periods W ≠ ⊤ ∧
        {s | s ∈ R ∧ q s ≤ h} ⊆ (TranslateIntersection.periods W : Set G) := by
  have grid := forceException hv hd hk ha hh
  obtain ⟨y,i,hp,hs⟩ := properSlice (S := {s | s ∈ R ∧ q s ≤ H}) hc.1 grid
  exact ⟨y,i,TranslateIntersection.smallSubgroup R hq hh' hp (hc.2 y i)
    (fun _ hr hx => hs ⟨hr,hx.trans hb⟩)⟩

end UniformLangHeight.FiberInequality

#print axioms UniformLangHeight.FiberInequality.forceException
#print axioms UniformLangHeight.FiberInequality.properSlice
#print axioms UniformLangHeight.FiberInequality.fiberConcentration
