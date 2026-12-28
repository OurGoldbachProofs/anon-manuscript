import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

/-- A one-sided leading term. Analytic continuation is a separate property. -/
def poleLimit (F : ℝ → ℝ) (a : ℝ) (b : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun h : ℝ => h^b * F (a+h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds c)

def poleOrder (F : ℝ → ℝ) (a : ℝ) (b : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ poleLimit F a b c

theorem regularLimit {F : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt F a) :
    poleLimit F a 0 (F a) := by
  have hi : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have ht : Filter.Tendsto (fun h : ℝ => a+h) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    simpa using (tendsto_const_nhds (x := a)).add hi
  simpa [poleLimit,Function.comp_def] using hf.tendsto.comp ht

end MalleConjectureAndStackyTamagawaSystems
