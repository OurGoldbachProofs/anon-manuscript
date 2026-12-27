import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

abbrev Point (n : ℕ) := Fin n → ℤ

def letters (p : Bool) : List ℤ := if p then [-1,1] else [-2,0,2]

def cons {n : ℕ} (a : ℤ) (x : Point n) : Point (n+1) := Fin.cons a x

def enum (p : Bool) : (n : ℕ) → ℤ → ℤ → List (Point n)
  | 0, e, s => if e = 0 ∧ s%4 = 0 then [0] else []
  | n+1, e, s => (letters p).flatMap fun a =>
    if a*a ≤ e then (enum p n (e-a*a) (s+a)).map (cons a) else []

theorem injectCons {n : ℕ} (a : ℤ) : Function.Injective (@cons n a) := by
  intro x y h
  funext i
  simpa [cons] using congrFun h i.succ

theorem unique (p : Bool) (n : ℕ) (e s : ℤ) : (enum p n e s).Nodup := by
  induction n generalizing e s with
  | zero => simp [enum]; split <;> simp
  | succ n ih =>
    rw [enum, List.nodup_flatMap]
    constructor
    · intro a _
      split
      · exact (ih _ _).map (injectCons a)
      · exact List.nodup_nil
    · have nd : (letters p).Nodup := by cases p <;> decide
      apply List.Pairwise.imp _ nd
      intro a b h
      apply List.disjoint_left.mpr
      intro x hx hy
      dsimp only at hx hy
      split at hx <;> [skip; contradiction]
      split at hy <;> [skip; contradiction]
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,g⟩ := List.mem_map.mp hy
      exact h (by simpa [cons] using congrFun g.symm 0)

def roots := enum false 8 8 0 ++ enum true 8 8 0

end SerreConjectureIITrialityAndExceptional.E8
