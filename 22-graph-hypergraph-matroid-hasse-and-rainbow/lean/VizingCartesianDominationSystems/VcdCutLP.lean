import VizingCartesianDominationSystems.VcdFullProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

def BandLP (x z t : ℚ) : Prop :=
  23 ≤ 250*x ∧ 5221*x ≤ 119250*z ∧ z ≤ 2*(3*t-2)

theorem band_dual {x z t : ℚ} (h : BandLP x z t) : 119370083/178875000 ≤ t := by
  obtain ⟨h1,h2,h3⟩ := h
  linarith

theorem band_vertex : BandLP (23/250) (120083/29812500) (119370083/178875000) := by
  norm_num [BandLP]

theorem band_strict : (2:ℚ)/3 + 120083/178875000 = 119370083/178875000 ∧ (2:ℚ)/3 < 119370083/178875000 := by
  norm_num

theorem excluded_diagonal {p : ℚ} (hp : 0 < p) (hb : p ≤ 1/3) :
    BothOrders p (1/2) p (1/2) (2/3) ∧
      ¬ p*p*(1-p) ≤ 2*(2-p)*(3*(2/3)-2) := by
  refine ⟨diagonal p hp hb,?_⟩
  have h := mul_pos (mul_pos hp hp) (show 0 < 1-p by linarith)
  linarith

theorem fixed_diagonal :
    BothOrders (1/3) (1/2) (1/3) (1/2) (2/3) ∧
    (1/3 : ℚ) + (1-1/3)*(1/2) = 2/3 ∧ (1/3 : ℚ) = (2/3)/2 := by
  exact ⟨diagonal _ (by norm_num) le_rfl,by norm_num,by norm_num⟩

end VizingCartesianDominationSystems
