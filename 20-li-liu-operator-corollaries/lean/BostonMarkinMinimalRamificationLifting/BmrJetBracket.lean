import BostonMarkinMinimalRamificationLifting.BmrJet

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

def wedge (a b : Jet) : ZMod 2 := a.x * b.y - b.x * a.y

theorem jet_bracket (a b : Jet) :
    ⁅a,b⁆ = ⟨0,0,0,wedge a b,0,
      a.xx * b.y + a.x * b.xy - b.xx * a.y - b.x * a.xy,
      a.xy * b.y + a.x * b.yy - b.xy * a.y - b.x * a.yy -
        wedge a b * (a.y + b.y)⟩ := by
  apply mul_right_cancel (b := b * a)
  rw [commutatorElement_def]
  have h : a * b * a⁻¹ * b⁻¹ * (b * a) = a * b := by group
  rw [h]
  change jetMul a b = jetMul _ (jetMul b a)
  ext <;> simp only [jetMul, wedge] <;> ring

theorem jet_double (a b d : Jet) :
    ⁅⁅a,b⁆,d⁆ = ⟨0,0,0,0,0,-d.x * wedge a b, wedge a b * d.y⟩ := by
  rw [jet_bracket, jet_bracket]
  simp [wedge]

theorem jet_quad (a b d e : Jet) : ⁅⁅⁅a,b⁆,d⁆,e⁆ = 1 := by
  rw [jet_double, jet_bracket]
  change _ = (⟨0,0,0,0,0,0,0⟩ : Jet)
  simp [wedge]

end BostonMarkinMinimalRamificationLifting

end
