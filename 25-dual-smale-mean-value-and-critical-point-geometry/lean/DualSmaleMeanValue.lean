module
public import DualSmaleMeanValue.DsmTangent
public import DualSmaleMeanValue.DsmResidue
public import DualSmaleMeanValue.DsmTriple
public import DualSmaleMeanValue.DsmHalfCount
public import DualSmaleMeanValue.DsmOptimal
public import DualSmaleMeanValue.DsmCluster
public import DualSmaleMeanValue.DsmLines
public import DualSmaleMeanValue.DsmMoments
public import DualSmaleMeanValue.DsmPair
public import DualSmaleMeanValue.DsmThreshold
public import DualSmaleMeanValue.DsmDegree11
public import DualSmaleMeanValue.DsmDegree12
public import DualSmaleMeanValue.DsmDegree13
public import DualSmaleMeanValue.DsmDegree14
public import DualSmaleMeanValue.DsmDegree15
public import DualSmaleMeanValue.DsmDegree16
public import DualSmaleMeanValue.DsmDegree17
public import DualSmaleMeanValue.DsmDegree18
public import DualSmaleMeanValue.DsmDegree19
public import DualSmaleMeanValue.DsmDegree20

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

/-- Conditional geometry, unconditional conclusion on that class. -/
theorem eleven {P : ℂ[X]} (h : Normal P 11) {z : ℂ} (hz : Crit P z)
    (hm : ∀ a : ℂ, Crit P a → ‖z‖ ≤ ‖a‖)
    (region : 3 ≤ rootMultiplicity z P.derivative ∨
      distanceSum P z ≤ 528/125 ∨ ∀ a : ℂ, Crit P a → ‖1-z/a‖ ≤ 66/125) :
    (∃ a : ℂ, a ≠ 0 ∧ Crit P a ∧ 1/11 ≤ ‖P.eval a/a‖) ∧
    ((∀ a : ℂ, Crit P a → ‖P.eval a/a‖ ≤ 1/11) ↔
      ∃ c : ℂ, c ≠ 0 ∧ P = model 11 c) := by
  have hs : Sharp P 11 := region.elim (nearest_mult_11 h hz hm) (degree_eleven_region h hz hm)
  exact ⟨by simpa using hs.bound (by decide),by simpa using hs.equality (by decide)⟩

theorem nearest_and_second :
    (∀ d : ℕ, 2 ≤ d → (NearestZero d ↔ 10 ≤ d)) ∧
    (∃ P : ℂ[X], Normal P 11 ∧ Large P 11 ∧
      ∀ a : ℂ, Crit P a → ‖a‖ ≤ 50/49 → ‖P.eval a/a‖ < 1/11) := by
  obtain ⟨h,hz,_,he,h1,h2,h3⟩ := first_two_fail
  refine ⟨fun _ hd => nearest_threshold hd,pairPoly,h,?_,?_⟩
  · exact ⟨_, by norm_num, (hz _).mpr (Or.inr (Or.inr rfl)),by simpa using h3⟩
  · intro a ha hm
    rcases (hz _).mp ha with rfl | rfl | rfl
    · exact h1
    · exact h2
    · norm_num at hm

#print axioms eleven
#print axioms nearest_and_second

end DualSmaleMeanValue
