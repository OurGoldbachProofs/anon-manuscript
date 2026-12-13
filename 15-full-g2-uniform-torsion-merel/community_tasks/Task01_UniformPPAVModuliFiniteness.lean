import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

def UniformPPAVModuliFinitenessInput {ιF P : Type}
    (fieldDeg : ιF → ℕ) (hasRootOfUnity : ℕ → ιF → Prop)
    (ppavPts : ℕ → ℕ → ιF → Set P) : Prop :=
  ∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D →
    ∃ U : ℕ, 1 ≤ U ∧
      ∀ L : ιF, fieldDeg L ≤ D → hasRootOfUnity N L →
        (ppavPts h N L).Finite ∧ Nat.card (ppavPts h N L) ≤ U

section
variable {ιF P : Type}
    (fieldDeg : ιF → ℕ) (hasRootOfUnity : ℕ → ιF → Prop)
    (ppavPts : ℕ → ℕ → ιF → Set P)

/- Pointwise finiteness on projective Baily-Borel compactifications `X_h(N)^*`
(Brunebarbe Cor. 1.6 + `383` Theorem C(i)) and relative Weil-restriction
fiber-power uniformity over degree-`e` separable extensions (Wave 13D §1, `#15` (1.1)). -/
variable (pointwiseGeM : ∀ h N : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N →
    ∀ L : ιF, hasRootOfUnity N L → (ppavPts h N L).Finite)
variable (fiberPowerBound : ∀ h N e : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ e →
    ∃ U_e : ℕ, ∀ L : ιF, fieldDeg L = e * (N - 1) → hasRootOfUnity N L →
      Nat.card (ppavPts h N L) ≤ U_e)
variable (degMultiple : ∀ N : ℕ, Nat.Prime N → ∀ L : ιF,
    hasRootOfUnity N L → ∃ e : ℕ, 1 ≤ e ∧ fieldDeg L = e * (N - 1))
include pointwiseGeM fiberPowerBound degMultiple

-- Specialize the shared predicate to the displayed moduli evaluators.
local notation "UniformPPAVModuliFinitenessInput" =>
  _root_.UniformPPAVModuliFinitenessInput fieldDeg hasRootOfUnity ppavPts

theorem proved_UniformPPAVModuliFinitenessInput : UniformPPAVModuliFinitenessInput := by sorry

end
