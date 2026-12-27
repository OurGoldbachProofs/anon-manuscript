import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExplicitLValuesAndPrimeBiases.CriticalDivisors

def critical (F : ℂ → ℂ) : Prop :=
  F 0 ≠ 0 ∧ F 1 ≠ 0 ∧ ∀ z : ℂ, F z = 0 → z.re = 1 / 2

def artinRH (L F factor : ℂ → ℂ) (a : ℕ) : Prop :=
  critical F ∧ ∀ z : ℂ, (a = 0 ∨ (z ≠ 0 ∧ z ≠ 1)) →
    F z = (z * (z - 1)) ^ a * factor z * L z

def dedekindRH (Z G : ℂ → ℂ) : Prop :=
  critical G ∧ ∀ z : ℂ, z ≠ 0 → z ≠ 1 → Z z = 0 → G z = 0

def symRH (L F Y : ℂ → ℂ) (m : ℕ) (pole : Bool) : Prop :=
  critical F ∧ ∀ z : ℂ, (pole = false ∨ (z ≠ 0 ∧ z ≠ 1)) →
    F z = (if pole then z * (z - 1) else 1) * Y z * L (z + (m : ℂ) / 2)

def rankStatement (L U : ℂ → ℂ) (r : ℕ) : Prop :=
  U 1 ≠ 0 ∧ ∀ᶠ z in nhds (1 : ℂ), L z = (z - 1) ^ r * U z

theorem artinEdge {L F Y : ℂ → ℂ} (h : artinRH L F Y 0) : L 1 ≠ 0 := by
  intro hz
  apply h.1.2.1
  rw [h.2 1 (Or.inl rfl), hz, mul_zero]

theorem offAxis {Z G : ℂ → ℂ} (h : dedekindRH Z G)
    {z : ℂ} (hz : z ≠ 0) (ho : z ≠ 1) (hr : z.re ≠ 1 / 2) : Z z ≠ 0 := by
  intro he
  exact hr (h.1.2.2 z (h.2 z hz ho he))

theorem symEdge {L F Y : ℂ → ℂ} {m : ℕ} (h : symRH L F Y m false) :
    L (1 + (m : ℂ) / 2) ≠ 0 := by
  intro hz
  apply h.1.2.1
  rw [h.2 1 (Or.inl rfl), hz, mul_zero]

theorem symLine {L F Y : ℂ → ℂ} {m : ℕ} (h : symRH L F Y m false)
    {z : ℂ} (hz : L (z + (m : ℂ) / 2) = 0) :
    (z + (m : ℂ) / 2).re = ((m : ℝ) + 1) / 2 := by
  have hf : F z = 0 := by rw [h.2 z (Or.inl rfl), hz, mul_zero]
  have ht := h.1.2.2 z hf
  simp [Complex.add_re, ht]
  ring

theorem centralVanish {L U : ℂ → ℂ} {r : ℕ} (h : rankStatement L U r)
    (hr : 0 < r) : L 1 = 0 := by
  rw [h.2.self_of_nhds, sub_self, zero_pow hr.ne', zero_mul]

theorem rankZero {L U : ℂ → ℂ} (h : rankStatement L U 0) : L 1 ≠ 0 := by
  rw [h.2.self_of_nhds, pow_zero, one_mul]
  exact h.1

theorem ellipticSeparation {L U F Y : ℂ → ℂ} {r : ℕ}
    (edge : symRH L F Y 1 false) (rank : rankStatement L U r) (hr : 0 < r) :
    L 1 = 0 ∧ L (3 / 2) ≠ 0 := by
  refine ⟨centralVanish rank hr, ?_⟩
  convert symEdge edge using 2
  push_cast
  ring

theorem adjoint {L F Y : ℂ → ℂ} (edge : symRH L F Y 2 false) : L 2 ≠ 0 := by
  convert symEdge edge using 2
  push_cast
  ring

end ExplicitLValuesAndPrimeBiases.CriticalDivisors
