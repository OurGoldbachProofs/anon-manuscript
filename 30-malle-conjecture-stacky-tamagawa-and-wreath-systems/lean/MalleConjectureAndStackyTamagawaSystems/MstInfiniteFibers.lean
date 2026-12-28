import MalleConjectureAndStackyTamagawaSystems.MstPoleComparison
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

variable {I : Type*} {a : ℝ} {b : ℕ}

theorem dominatedFibers (F : I → ℝ → ℝ) (c bound : I → ℝ)
    (hs : Summable bound) (hc : ∀ i, poleLimit (F i) a b (c i))
    (hd : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, ‖h^b * F i (a+h)‖ ≤ bound i) :
    poleLimit (fun x => ∑' i, F i x) a b (∑' i, c i) := by
  have ht := tendsto_tsum_of_dominated_convergence (f := fun h i => h^b * F i (a+h))
    (g := c) hs hc hd
  unfold poleLimit
  simpa only [tsum_mul_left] using ht

theorem commonScale {F : ℝ → ℝ} {c : ℝ} {e : ℕ} (hf : poleLimit F a e c) (he : e ≤ b) :
    poleLimit F a b (if e = b then c else 0) := by
  split
  · subst b
    exact hf
  · exact poleLowerVanishes hf (by omega)

end MalleConjectureAndStackyTamagawaSystems
