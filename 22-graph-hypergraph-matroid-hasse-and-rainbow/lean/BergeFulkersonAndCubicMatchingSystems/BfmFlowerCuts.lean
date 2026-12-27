import BergeFulkersonAndCubicMatchingSystems.BfmFlowerGraph
import BergeFulkersonAndCubicMatchingSystems.BfmMazGraph
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! Between consecutive hubs there are three disjoint paths of length
three. They witness directly that there is no cut with one edge. -/

instance : Fintype Node where
  elems := {.a, .b, .c, .d}
  complete := by intro t; cases t <;> simp

instance : Fintype Bar where
  elems := {.ab, .bc, .bd, .aa, .cd, .dc}
  complete := by intro t; cases t <;> simp

def flower (k : Nat) : Maz.Graph (Vertex k) (Edge k) where
  left := src
  right := dst
  star := graph k
  proper := loopless
  distinctAt := starDistinct
  incident := fun v e => endpoints e v

theorem flowerSimple (k : Nat) : Maz.Simple (flower k) := by
  rintro e f (⟨hl, hr⟩ | ⟨hl, hr⟩)
  · exact orderedUnique e f hl hr
  · exact (noReverse e f hl hr).elim

theorem hubEquality {k : Nat} (e : Edge k) (f : Vertex k → Bool)
    (h : ∀ u, u ≠ e → f (src u) = f (dst u)) (i : Col k) :
    f (i, .b) = f (next i, .b) := by
  by_cases ht : (i, Bar.ab) = e ∨ (i, Bar.aa) = e ∨ (next i, Bar.ab) = e
  · have hc : (i, Bar.bc) ≠ e := by rcases ht with rfl | rfl | rfl <;> simp
    have hr : (i, Bar.cd) ≠ e := by rcases ht with rfl | rfl | rfl <;> simp
    have hd : (next i, Bar.bd) ≠ e := by rcases ht with rfl | rfl | rfl <;> simp
    exact (h _ hc).trans ((h _ hr).trans (h _ hd).symm)
  · have ha : (i, Bar.ab) ≠ e := fun h₀ => ht (.inl h₀)
    have hr : (i, Bar.aa) ≠ e := fun h₀ => ht (.inr (.inl h₀))
    have hb : (next i, Bar.ab) ≠ e := fun h₀ => ht (.inr (.inr h₀))
    exact (h _ ha).trans ((h _ hr).trans (h _ hb).symm)

theorem flowerBridgeless (k : Nat) : Maz.Bridgeless (flower k) := by
  rintro ⟨i, t⟩ f h
  have he := hubEquality (i,t) f h i
  change ∀ u, u ≠ (i, t) → f (src u) = f (dst u) at h
  change f (src (i, t)) = f (dst (i, t))
  cases t
  · exact he.trans ((h (next i, .ab) (by simp [nextNe])).trans (h (i, .aa) (by simp)).symm)
  · exact he.trans ((h (next i, .bd) (by simp)).trans (h (i, .cd) (by simp)).symm)
  · exact he.trans ((h (next i, .bc) (by simp)).trans (h (i, .dc) (by simp)).symm)
  · exact (h (i, .ab) (by simp)).symm.trans (he.trans (h (next i, .ab) (by simp)))
  · exact (h (i, .bc) (by simp)).symm.trans (he.trans (h (next i, .bd) (by simp)))
  · exact (h (i, .bd) (by simp)).symm.trans (he.trans (h (next i, .bc) (by simp)))

theorem vertexCount (k : Nat) : Fintype.card (Vertex k) = (2*k+3) * 4 := by
  rw [Fintype.card_prod, Fintype.card_fin, show Fintype.card Node = 4 by decide]

theorem edgeCount (k : Nat) : Fintype.card (Edge k) = (2*k+3) * 6 := by
  rw [Fintype.card_prod, Fintype.card_fin, show Fintype.card Bar = 6 by decide]

end Bfm.Flower
