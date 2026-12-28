import CaccettaHaggkvistFlagAlgebraSystems.ChcTransCycle
import Mathlib.Algebra.Group.Equiv.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc

/-! Cayley digraphs use right multiplication by elements of S.
The translating permutations act on the left, including in nonabelian groups. -/

variable {G : Type} [Group G]

def Cayley (S : Finset G) (x y : G) : Prop := x⁻¹ * y ∈ S

namespace Cayley

variable {S : Finset G} {x y : G}

theorem arc_iff : Cayley S x y ↔ ∃ s ∈ S, x * s = y := by
  constructor
  · intro he
    exact ⟨x⁻¹ * y, he, mul_inv_cancel_left _ _⟩
  · rintro ⟨s, hs, rfl⟩
    rw [Cayley, inv_mul_cancel_left]
    exact hs

theorem loopless_iff : Loopless (Cayley S) ↔ (1 : G) ∉ S := by
  constructor
  · intro h
    simpa [Cayley] using h 1
  · intro h x
    simpa [Cayley] using h

theorem oriented_iff : Oriented (Cayley S) ↔ ∀ s ∈ S, s⁻¹ ∉ S := by
  constructor
  · intro h s hs hi
    have he : Cayley S 1 s := by simpa [Cayley] using hs
    exact h he (by simpa [Cayley] using hi)
  · intro h x y hxy hyx
    exact h (x⁻¹ * y) hxy (by simpa [mul_inv_rev] using (show y⁻¹ * x ∈ S from hyx))

theorem left_action (g : G) :
    Cayley S (g * x) (g * y) ↔ Cayley S x y := by
  simp only [Cayley, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem transitive (S : Finset G) : VertexTransitive (Cayley S) := by
  intro x y
  refine ⟨Equiv.mulLeft (y * x⁻¹), ?_, fun _ _ => left_action _⟩
  exact inv_mul_cancel_right _ _

variable [Fintype G]

theorem neighborhood (S : Finset G) (x : G) :
    out (Cayley S) x = S.map (Equiv.mulLeft x).toEmbedding := by
  ext y
  rw [mem_out, arc_iff, Finset.mem_map]
  rfl

theorem regular (S : Finset G) : Regular (Cayley S) S.card := by
  intro x
  rw [neighborhood, Finset.card_map]

theorem minOut (S : Finset G) : MinOut (Cayley S) S.card :=
  fun x => (regular S x).ge

theorem delta_eq (S : Finset G) : delta (Cayley S) = S.card := by
  apply Nat.le_antisymm
  · exact (minOut_delta (Cayley S) 1).trans (regular S _).le
  · exact (minOut_iff _).mp (minOut S)

theorem short {r : ℕ} (hS : 1 ∉ S) (hn : Fintype.card G ≤ r * S.card) :
    Short (Cayley S) r :=
  vertexTransitive_short 1 (loopless_iff.mpr hS) (transitive S) (minOut S) hn

end Cayley

end Chc
