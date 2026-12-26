import AllQGoldbach.SmallOddP.SmallOddPMargins
import AllQGoldbach.SmallOddP.Prop28Audit
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.SmallOddP.SmallOddPAssembly

/-- A mark with a nonzero discrepancy could only be in this closed triangle. -/
def Triangle (u v : ℚ) : Prop :=
  1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ 5*v+2*u ≤ 3

def Survives (p u v : ℚ) : Prop :=
  Triangle u v ∧ (p^2+1)*(v-u) ≥ (p+1)*(1-2*u) ∧
    (14*u+8*v ≤ 9 ∨ u+6*v ≤ 3)

def Edge (x t : ℚ) : ℚ := if x < t then x-1/3 else 0

def FreeWeight (u v t : ℚ) : ℚ :=
  (u-1/3)*(v-1/3) - Edge u t * (v-1/3) - Edge v t * (u-1/3)

theorem lowStrip {u v t : ℚ} (hu : u < t) (hv : t ≤ v) :
    FreeWeight u v t = 0 := by
  unfold FreeWeight Edge
  rw [ite_eq_left hu, ite_eq_right (not_lt.mpr hv)]
  ring

/-- Analytic deletions are hypotheses about a cell predicate, with strict margins.
    The last input is the progression error criterion in logarithmic units. -/
structure Deletions (p : ℚ) (ψ : ℚ → ℚ → ℝ) (logQ : ℝ)
    (vanishes : ℚ → ℚ → Prop) : Prop where
  single : ∀ u v : ℚ, Triangle u v →
    (p-1)*(v-u) < 1-u-v → vanishes u v
  weighted : ∀ u v : ℚ, Triangle u v →
    (1-u-v) ≤ (p-1)*(v-u) →
    (∃ a l : ℚ, 0 < l ∧ p*l < a ∧ (p-1)*a < 1-u-v ∧ v-u < a+l ∧ p*l < v-u) →
    vanishes u v
  fourth : ∀ u v : ℚ, Triangle u v → 9 < 14*u+8*v → 3 < u+6*v → vanishes u v
  progression : ∀ u v : ℚ, Triangle u v → 1/3 < v → ψ u v < logQ → vanishes u v

theorem reduction {p t : ℚ} {logQ : ℝ} {ψ : ℚ → ℚ → ℝ} {V : ℚ → ℚ → Prop}
    (hp : 3 ≤ p) (ht : 1/3 < t) (inputs : Deletions p ψ logQ V)
    (cut : ∀ u v : ℚ, Survives p u v → t ≤ v)
    {u v : ℚ} (h : Triangle u v) (hn : ¬ V u v) (hw : FreeWeight u v t ≠ 0) :
    Survives p u v ∧ t ≤ u ∧ logQ ≤ ψ u v := by
  have hb := le_of_not_gt (mt (inputs.single u v h) hn)
  have hc : (p+1)*(1-2*u) ≤ (p^2+1)*(v-u) := by
    apply le_of_not_gt
    intro bad
    have hd := (SmallOddPMargins.auxiliaryConversion p u v).mpr bad
    exact hn (inputs.weighted u v h hb (SmallOddPMargins.feasible hp hb hd))
  have hk : 14*u+8*v ≤ 9 ∨ u+6*v ≤ 3 := by
    by_cases bad : 14*u+8*v ≤ 9
    · exact Or.inl bad
    · exact Or.inr (le_of_not_gt (mt (inputs.fourth u v h (lt_of_not_ge bad)) hn))
  have hs : Survives p u v := ⟨h,hc,hk⟩
  have hv := cut u v hs
  exact ⟨hs, le_of_not_gt (fun hu => hw (lowStrip hu hv)),
    le_of_not_gt (mt (inputs.progression u v h (lt_of_lt_of_le ht hv)) hn)⟩

theorem sevenCut (u v : ℚ) (h : Survives 7 u v) : 3/8 ≤ v := by
  rcases h with ⟨⟨_,_,hh,_⟩,hw,_⟩
  linarith

theorem elevenCut (u v : ℚ) (h : Survives 11 u v) : 73/195 ≤ v := by
  rcases h with ⟨⟨_,_,hh,_⟩,hw,_⟩
  linarith

theorem thirteenCut (u v : ℚ) (h : Survives 13 u v) : 99/269 ≤ v := by
  rcases h with ⟨⟨_,_,hh,_⟩,hw,_⟩
  linarith

end ExactOddAsymptotic.SmallOddP.SmallOddPAssembly
