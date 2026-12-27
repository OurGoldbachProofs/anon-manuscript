import BergeFulkersonAndCubicMatchingSystems.BfmFlowerParity
import BergeFulkersonAndCubicMatchingSystems.BfmFlowerOrientation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm.Flower

/-! Read a column from left to right. A row omits one spoke at the
hub and hence exactly two of the six rail ends. Around an odd ring
this forces exactly one omission in every rail triple. -/

variable {k : Nat}

def rails (d : Edge k → Dir) (i : Col k) : Star Dir :=
  (d (i, .aa), d (i, .cd), d (i, .dc))

def hub (d : Edge k → Dir) (i : Col k) : Star Dir :=
  (d (i, .ab), d (i, .bc), d (i, .bd))

def exchange (s : Star Dir) : Star Dir := (s.1, s.2.2, s.2.1)

def cell (s : Star Dir) (a : Fin 3) : Dir :=
  if a = 0 then s.1 else if a = 1 then s.2.1 else s.2.2

def leaf (a : Fin 3) : Node :=
  if a = 0 then .a else if a = 1 then .c else .d

def side (h p q : Dir) : Star Dir := (turn h, q, turn p)

theorem hubView (d : Edge k → Dir) (i : Col k) :
    atVertex (graph k) src d (i, .b) = hub d i := by
  simp [atVertex, graph, src, outward, hub]

theorem sideView (d : Edge k → Dir) (i : Col k) (a : Fin 3) :
    atVertex (graph k) src d (next i, leaf a) =
      side (cell (hub d (next i)) a) (cell (exchange (rails d i)) a)
        (cell (rails d (next i)) a) := by
  fin_cases a
  · change atVertex (graph k) src d (next i, .a) =
      (turn (d (next i, .ab)), d (next i, .aa), turn (d (i, .aa)))
    simp [atVertex, graph, src, outward, Ne.symm (nextNe i)]
  · change atVertex (graph k) src d (next i, .c) =
      (turn (d (next i, .bc)), d (next i, .cd), turn (d (i, .dc)))
    simp [atVertex, graph, src, outward]
  · change atVertex (graph k) src d (next i, .d) =
      (turn (d (next i, .bd)), d (next i, .dc), turn (d (i, .cd)))
    simp [atVertex, graph, src, outward]

def misses (s : Star Dir) : Nat :=
  (s.1 == Dir.z).toNat + (s.2.1 == Dir.z).toNat + (s.2.2 == Dir.z).toNat

theorem sideMiss {h p q : Dir} (a : Legal (side h p q)) :
    (h == Dir.z).toNat + (p == Dir.z).toNat + (q == Dir.z).toNat = 1 := by
  revert a
  unfold Legal One
  cases h <;> cases p <;> cases q <;> decide

theorem columnMiss {d : Edge k → Dir} (h : ∀ v, Legal (atVertex (graph k) src d v))
    (i : Col k) : misses (rails d (next i)) + misses (rails d i) = 2 := by
  have a := h (next i, .b)
  rw [hubView] at a
  have b : misses (hub d (next i)) = 1 := a.1
  have c (t : Fin 3) := h (next i, leaf t)
  simp only [sideView] at c
  have c₀ := sideMiss (c 0)
  have c₁ := sideMiss (c 1)
  have c₂ := sideMiss (c 2)
  simp [cell, exchange, misses] at c₀ c₁ c₂ b ⊢
  omega

theorem carryAll (p : Col k → Prop) (h₀ : p 0)
    (hs : ∀ i, p i → p (next i)) : ∀ i, p i := by
  rintro ⟨n, hn⟩
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have h₁ := hs ⟨n, by omega⟩ (ih (by omega))
    simp only [next, show n ≠ 2*k+2 by omega, ↓reduceIte] at h₁
    exact h₁

theorem oddConstant (f : Col k → Nat) (h : ∀ i, f (next i) + f i = 2) :
    ∀ i, f i = 1 := by
  have h₀ : f 0 = 1 := by
    by_contra hne
    have never : ∀ i, f i ≠ 1 := carryAll (fun i => f i ≠ 1) hne
      (fun i hi => by have := h i; omega)
    refine parityFlipImpossible (fun i => decide (f i = 0)) (fun i => ?_)
    have := h i
    have := never i
    by_cases ht : f i = 0
    · simp [ht, show f (next i) ≠ 0 by omega]
    · simp [ht, show f (next i) = 0 by omega]
  exact carryAll (fun i => f i = 1) h₀ (fun i hi => by have := h i; omega)

theorem singleMiss {d : Edge k → Dir} (h : ∀ v, Legal (atVertex (graph k) src d v)) :
    ∀ i, misses (rails d i) = 1 :=
  oddConstant _ (columnMiss h)

theorem exchangeMiss (s : Star Dir) : misses (exchange s) = misses s := by
  simp only [misses, exchange]
  omega

def owner (s : Star Dir) : Fin 3 :=
  if s.1 = .z then 0 else if s.2.1 = .z then 1 else 2

theorem ownerZero (s : Star Dir) (h : misses s = 1) : cell s (owner s) = .z := by
  revert h
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem zeroOwner (s : Star Dir) (h : misses s = 1) :
    ∀ t, cell s t = .z → owner s = t := by
  revert h
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

def swap (a : Fin 3) : Fin 3 :=
  if a = 0 then 0 else if a = 1 then 2 else 1

theorem exchangeOwner (s : Star Dir) (h : misses s = 1) :
    owner (exchange s) = swap (owner s) := by
  revert h
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

end Bfm.Flower
