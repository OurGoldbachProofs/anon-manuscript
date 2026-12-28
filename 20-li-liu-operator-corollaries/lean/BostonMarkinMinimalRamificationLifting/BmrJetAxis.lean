import BostonMarkinMinimalRamificationLifting.BmrJetBracket

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

open scoped commutatorElement

def axes (a b : Jet) : Prop := a.x = 1 ∧ a.y = 0 ∧ b.x = 0 ∧ b.y = 1

theorem axes_basis : axes jetX jetY := ⟨rfl,rfl,rfl,rfl⟩

theorem jet_flat (a b g : Jet) (h : axes a b)
    (ha : ⁅⁅g,a⁆,g⁆ = 1) (hb : ⁅⁅g,b⁆,g⁆ = 1) : g.x = 0 ∧ g.y = 0 := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  rw [jet_double] at ha hb
  have hx := congrArg Jet.xxy hb
  have hy := congrArg Jet.xyy ha
  change -g.x * wedge g b = 0 at hx
  change wedge g a * g.y = 0 at hy
  simp [wedge, h₃, h₄] at hx
  simp [wedge, h₁, h₂] at hy
  exact ⟨hx,hy⟩

theorem jet_xxy_ne : ⁅⁅jetX, jetY⁆,jetX⁆ ≠ 1 := by
  rw [jet_double]
  intro h
  have hx := congrArg Jet.xxy h
  change -(1 : ZMod 2) * (1 * 1 - 0 * 0) = 0 at hx
  simp at hx

end BostonMarkinMinimalRamificationLifting

end
