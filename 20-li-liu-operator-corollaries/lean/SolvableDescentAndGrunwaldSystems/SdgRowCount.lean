import SolvableDescentAndGrunwaldSystems.SdgSmithCounting
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! A canonical binary row never consists solely of the second color. -/
abbrev shortRow (n : ℕ) := {f : Fin n → Bool // f ≠ fun _ => true}

theorem shortRow_size (n : ℕ) : Fintype.card (shortRow n) = 2^n - 1 := by
  unfold shortRow
  rw [Fintype.card_subtype_compl (fun f : Fin n → Bool => f = fun _ => true),
    Fintype.card_subtype_eq,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

def firstRow (r : shortRow 6) : shortRow 7 :=
  ⟨Fin.cons true r.val, fun h => r.property (funext fun i => by
    simpa only [Fin.cons_succ] using congrFun h i.succ)⟩

theorem first_inj : Function.Injective firstRow := by
  intro a b he
  apply Subtype.ext
  funext i
  exact congrArg (fun r : shortRow 7 => r.val i.succ) he

def exchangeHead (r : shortRow 7) : shortRow 7 :=
  ⟨r.val ∘ Equiv.swap 0 1,fun h => r.property (funext fun i => by
    simpa using congrFun h (Equiv.swap (0 : Fin 7) 1 i))⟩

theorem exchange_involutive : Function.Involutive exchangeHead := by
  intro r
  apply Subtype.ext
  funext i
  simp [exchangeHead]

end SolvableDescentAndGrunwaldSystems
