import ThinPrimeBV.Directions
import ThinPrimeBV.Projection
import ThinPrimeBV.Restrictions
import ThinPrimeBV.Assembly
import ThinPrimeBV.Sieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV

/-- A public entry point retaining every unformalized estimate in the premise. -/
theorem weighted_and_factored {c d : ℕ} {t : ℚ} {main : Assembly.ErrorTerm}
    (ht : t < 1/6) (est : Assembly.Decomposition c d t main) (r s : ℕ → ℕ)
    [DecidableRel (Assembly.factored r s)] :
    Assembly.Distributed t (Assembly.count c d Assembly.primeLog Assembly.primeNorm - main) ∧
    Assembly.Distributed t (Assembly.subfamily (Assembly.factored r s)
      (Assembly.count c d Assembly.primeLog Assembly.primeNorm - main)) :=
  ⟨Assembly.conditional_distribution ht est, Assembly.conditional_factored ht est r s⟩

theorem cubic_exclusion (u v t : ℚ) (ht : 0 ≤ t) (hv : 1/3 ≤ v)
    (hl : 1/3+2*t < u) (hu : u+v+3*t/2 < 2/3) : False := by
  linarith

theorem common_witness : (1/7 : ℚ) < 5/32 ∧
    (∀ b : ℚ, 0 < b → b ≤ 1/6 → Levels.Scales (5/32) b (1/2)) :=
  ⟨by norm_num, fun b hb h => Levels.third_split _ b (by norm_num) hb h⟩

end ThinPrimeBV
