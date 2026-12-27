import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformitySiegelAndNonSplitCartan.Symplectic
variable {K : Type*} [Field K]

/-- Coordinates x₁, x₂, y₂, y₁. -/
abbrev Quad (K : Type*) := K × K × K × K

def eA : Quad K := (1, 0, 0, 0)
def eB : Quad K := (0, 1, 0, 0)
def eC : Quad K := (0, 0, 1, 0)
def eD : Quad K := (0, 0, 0, 1)

def altFour (x y : Quad K) : K :=
  x.1 * y.2.2.2 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1 - x.2.2.2 * y.1

theorem fourAlt (x : Quad K) : altFour x x = 0 := by unfold altFour; ring

theorem fourSeparates (x : Quad K) (h : ∀ y, altFour x y = 0) : x = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa [altFour, eD] using h eD
  · simpa [altFour, eC] using h eC
  · simpa [altFour, eB] using h eB
  · simpa [altFour, eA] using h eA

theorem fourExpand (x : Quad K) :
    x = x.1 • eA + x.2.1 • eB + x.2.2.1 • eC + x.2.2.2 • eD := by
  ext <;> simp [eA, eB, eC, eD]

/-- Stabilization of the first coordinate line in the symplectic group. -/
def klingen (S : Quad K →ₗ[K] Quad K) : Prop :=
  (∀ x y, altFour (S x) (S y) = altFour x y) ∧ ∃ a : K, S eA = a • eA

theorem klingenBijective [Finite K] {S : Quad K →ₗ[K] Quad K} (h : klingen S) :
    Function.Bijective S := by
  apply Finite.injective_iff_bijective.mp
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply fourSeparates
  intro y
  rw [← h.1, hx]
  simp [altFour]

def commutesKlingen (T : Quad K →ₗ[K] Quad K) : Prop :=
  ∀ S : Quad K →ₗ[K] Quad K, klingen S → ∀ x, T (S x) = S (T x)

end SerreUniformitySiegelAndNonSplitCartan.Symplectic
