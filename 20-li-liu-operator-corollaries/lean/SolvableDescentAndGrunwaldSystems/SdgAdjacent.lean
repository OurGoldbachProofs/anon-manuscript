import SolvableDescentAndGrunwaldSystems.SdgVariation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Consecutive, forward differences on a rectangular array, with the boundary retained. -/
variable {A : Type*} [AddCommGroup A] {m n r : ℕ}

def adjacent (f : Fin (m+1) → Fin (n+1) → Fin (r+1) → A)
    (i : Fin m) (j : Fin n) (k : Fin r) : A :=
  delta f i.castSucc i.succ j.castSucc j.succ k.castSucc k.succ

def prefixSum (f : Fin m → A) (x : Fin (m+1)) : A :=
  ∑ i ∈ Finset.range x.val, if hi : i < m then f ⟨i, hi⟩ else 0

theorem prefix_step (f : Fin m → A) (i : Fin m) :
    prefixSum f i.succ - prefixSum f i.castSucc = f i := by
  simp [prefixSum, Finset.sum_range_succ, i.isLt]

theorem prefix_zero (f : Fin m → A) : prefixSum f 0 = 0 := by
  simp [prefixSum]

def integrateGrid (g : Fin m → Fin n → Fin r → A) (i : Fin (m+1))
    (j : Fin (n+1)) (k : Fin (r+1)) : A :=
  prefixSum (fun a => prefixSum (fun b => prefixSum (g a b) k) j) i

end SolvableDescentAndGrunwaldSystems
