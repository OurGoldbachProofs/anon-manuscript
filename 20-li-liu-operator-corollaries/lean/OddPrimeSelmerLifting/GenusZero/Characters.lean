import OddPrimeSelmerLifting.Detection
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting.GenusZero

section
variable {G U : Type} [Group G] [CommGroup U]

def twist (χ ε : G →* U) : G →* U := χ * ε
def partner (ω χ : G →* U) : G →* U := ω * χ⁻¹

theorem weil (ω χ : G →* U) (g : G) :
    χ g * partner ω χ g = ω g := by simp [partner, mul_comm, mul_left_comm]

theorem dual_twist (ω χ ε : G →* U) (quad : ε * ε = 1) :
    partner ω (twist χ ε) = twist (partner ω χ) ε := by
  have e : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right quad
  simp [partner, twist, mul_inv_rev, e, mul_comm, mul_left_comm]

theorem fixed_iff (χ ε : G →* U) : twist χ ε = χ ↔ ε = 1 := by
  rw [twist, mul_eq_left]

theorem restriction_iff {H : Type} [Group H] (ι : H →* G) (χ ε : G →* U) :
    (twist χ ε).comp ι = χ.comp ι ↔ ∀ h, ε (ι h) = 1 := by
  constructor
  · intro e h
    have he := DFunLike.congr_fun e h
    simpa [twist] using he
  · intro e
    ext h
    simp [twist, e]

/-- A different inertia witness for each prime excludes a fixed finite
list of coefficient characters, even on a fixed base change. -/
theorem moving {P : Type} [Infinite P] (χ : G →* U) (ε : P → G →* U)
    (ram : ∀ p q, p ≠ q → ∃ g, ε p g ≠ 1 ∧ ε q g = 1)
    (L : Finset (G →* U)) : ∃ p, twist χ (ε p) ∉ L := by
  by_contra! bad
  let f : P → ↥L := fun p => ⟨twist χ (ε p), bad p⟩
  have hf : Function.Injective f := by
    intro p q h
    have e : ε p = ε q := mul_left_cancel (congrArg Subtype.val h : χ * ε p = χ * ε q)
    by_contra ne
    obtain ⟨g,hg,eq⟩ := ram p q ne
    exact hg (e ▸ eq)
  let := Finite.of_injective f hf
  exact not_finite P

theorem no_twist_trivial (χ ε : G →* U) (quad : ε*ε = 1) (h : χ*χ ≠ 1) :
    twist χ ε ≠ 1 := by
  intro e
  rw [twist] at e
  apply h
  rw [← inv_eq_of_mul_eq_one_left e, ← mul_inv_rev, quad, inv_one]

end

end OddPrimeSelmerLifting.GenusZero
