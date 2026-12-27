import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace WildSix

def c₂ (e u : ℕ) : ℕ :=
  if e=0 ∨ e=2 then
    if u=1 then 3 else if e=2 ∧ u%4=3 then 2 else 1
  else if e=3 then 2 else 1

def c₃ (e u : ℕ) : ℕ :=
  if (e=0 ∨ e=3) ∧ (u=1 ∨ u=8) then 2
  else if e=3 ∧ (u=2 ∨ u=4) then 3
  else if (e=2 ∨ e=4) ∧ u%3=1 then 3 else 1

def minus₂ (e u : ℕ) : Bool := decide (e=0 ∨ e=2 ∨ u%4=3)
def minus₃ (e u : ℕ) : Bool :=
  match e with
  | 0 => decide (u=5 ∨ u=7)
  | 3 => decide (u=2 ∨ u=4)
  | 1 | 2 => decide (u%3=1)
  | _ => decide (u%3=2)

def unit₃ (j : Fin 6) : ℕ := [1,2,4,5,7,8].getD j 0
def unit₂ (j : Fin 4) : ℕ := 2*j.val+1
def ker₂ (e u : ℕ) : ℕ := if e%2=0 ∧ u=1 then 3 else 1
def ker₃ (e u : ℕ) : ℕ := if e%2=0 ∧ u%3=1 then 3 else 1

def image₂ (e u : ℕ) : ℕ :=
  ker₂ e u * c₂ e ((5*u)%8) / c₂ e u
def image₃ (e u : ℕ) : ℕ :=
  ker₃ e u * c₃ ((e+3)%6) (9-u) * 3^(e/3) / c₃ e u

theorem dyadic : ∀ e : Fin 6, ∀ j : Fin 4,
    let u := unit₂ j
    let v := (5*u)%8
    image₂ e u * image₂ e v = ker₂ e u * ker₂ e v ∧
    minus₂ e u = minus₂ e v ∧ image₂ e u ∈ [1,3] := by decide +kernel

theorem triadic : ∀ e : Fin 6, ∀ j : Fin 6,
    let u := unit₃ j
    let v := 9-u
    let d := (e.val+3)%6
    image₃ e u * image₃ d v = 3 * ker₃ e u * ker₃ d v ∧
    minus₃ e u = minus₃ d v ∧ image₃ e u ∈ [1,3,9] := by decide +kernel

theorem torsion_jump : image₃ 0 1 = 3 ∧ image₃ 0 7 = 9 ∧
    ker₃ 0 1 = ker₃ 0 7 := by decide +kernel

theorem sixth_units : (∀ j : Fin 4, (unit₂ j)^6 % 8 = 1) ∧
    (∀ j : Fin 6, (unit₃ j)^6 % 9 = 1) := by decide +kernel

end WildSix

end HigherOrderTwists
