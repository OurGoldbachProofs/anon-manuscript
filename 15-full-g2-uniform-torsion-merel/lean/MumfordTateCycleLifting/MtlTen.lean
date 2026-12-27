module

public import MumfordTateCycleLifting.MtlCatalogue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting
namespace Ten

/-- First use isotypy at an interpolation prime. -/
theorem alternatives (f : Factor) (m : ℕ) (hf : admissible f)
    (hp : tensorSign (polarization f) m = .negative) (hd : 20 = dimension f ^ m) :
    m = 1 ∧ (standard f ∨ f = .exterior 6 3) := by
  obtain ⟨s, hs⟩ := isotypic_catalogue (g := 10) (by decide) (by decide) f hf hp hd
  cases s <;> simp only [Fits] at hs
  · exact ⟨hs.2, .inl hs.1⟩
  all_goals
    first
    | exact ⟨hs.2, .inr hs.1⟩
    | rw [hs.2.2, hs.2.1] at hd; contradiction
    | rw [hs.2, hs.1] at hd; contradiction

/-- The exponents from the four two-term columns and the middle column
of the five-variable alternant, written in strictly decreasing order. -/
def exps (b : ℕ) : List ℕ :=
  (if b % 16 ≥ 8 then [8] else []) ++
  (if b % 8 ≥ 4 then [7] else []) ++
  (if b % 4 ≥ 2 then [6] else []) ++
  (if b % 2 ≥ 1 then [5] else []) ++ [4] ++
  (if b % 2 < 1 then [3] else []) ++
  (if b % 4 < 2 then [2] else []) ++
  (if b % 8 < 4 then [1] else []) ++
  (if b % 16 < 8 then [0] else [])

/-- Degree d in the exterior algebra of the ten pair weights. -/
def packet (d : ℕ) : List (List ℕ) :=
  ((List.range 16).map exps).filter fun u => u.sum == 10 + 2*d

def vertical (j : ℕ) (x y : List ℕ) : Bool :=
  (x.zip y).all fun z => z.1 + j == z.2 || z.1 + j == z.2 + 1

def count (r j : ℕ) : ℕ :=
  if j > r then 0 else
    ((packet (r-j)).map fun x => ((packet (r+j)).filter (vertical j x)).length).sum

/-- Coefficient of the determinant character of weight r. -/
def middle (r : ℕ) : ℤ :=
  (count r 0 : ℤ) - count r 1 + count r 2 - count r 3 + count r 4 - count r 5

theorem all_exterior {r : ℕ} (hr : r ≤ 10) : middle r = 1 := by
  interval_cases r <;> decide

theorem first_powers {m : ℕ} (hm : 1 ≤ m) (hu : m ≤ 3) :
    altFour m 4 0 4 1 0 = altFour m 3 (-1) 3 0 (-1) := by
  interval_cases m <;> decide

/-- Numerator for the dimension formula on a six-variable partition. -/
def vand : List ℕ → ℕ
  | [] => 1
  | x :: xs => (xs.map fun y => x - y).prod * vand xs

def size (a : List ℕ) : ℕ := vand (List.zipWith (· + ·) a [5,4,3,2,1,0]) / vand [5,4,3,2,1,0]

theorem symmetric_square :
    size [2,2,2,0,0,0] = 175 ∧ size [2,1,1,1,1,0] = 35 ∧
    175 + 35 = Nat.choose 21 2 := by decide

theorem exterior_cube :
    size [3,3,1,1,1,0] = 560 ∧ size [3,2,2,2,0,0] = 560 ∧
    size [1,1,1,0,0,0] = 20 ∧ 560 + 560 + 20 = Nat.choose 20 3 := by decide

variable {S K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Specialize to the two possible invariant counts on the variety
itself. One nonzero algebraic polarization power is enough. -/
theorem single_variety (a : Realizations S K V) (r : ℕ) (hr : r ≤ 10)
    (trace : Module.finrank K a.tate = 1 ∨ (Module.finrank K a.tate : ℤ) = middle r)
    (x : V) (hx : x ∈ Submodule.span K a.cycles.generic) (hne : x ≠ 0) :
    Submodule.span K a.cycles.generic = a.tate := by
  have h : Module.finrank K a.tate = 1 := by
    rw [all_exterior hr] at trace
    omega
  have hpos : 0 < Module.finrank K (Submodule.span K a.cycles.generic) := by
    by_contra! hh
    have hb : (⊥ : Submodule K V) = Submodule.span K a.cycles.generic :=
      Submodule.eq_of_le_of_finrank_le bot_le (hh.trans (Nat.zero_le _))
    rw [← hb] at hx
    exact hne hx
  exact Submodule.eq_of_le_of_finrank_le (a.cycleHodge.trans a.absoluteHodge) (by omega)

/-- In the exterior-cube case there is one more invariant
than the ten products of three divisor classes on the square in codimension three. -/
theorem one_more (a : Realizations S K V) (d : Submodule K V)
    (inside : d ≤ Submodule.span K a.cycles.generic)
    (base : altSix (sixTable .symp) 2 = 720 * (Module.finrank K d : ℤ))
    (trace : altSix (sixTable .wedge3) 2 = 720 * (Module.finrank K a.tate : ℤ))
    (x : V) (hx : x ∈ Submodule.span K a.cycles.generic) (extra : x ∉ d) :
    Submodule.span K a.cycles.generic = a.tate := by
  have h := first_detection.2.1
  rw [base, trace] at h
  have ht : d < Submodule.span K a.cycles.generic :=
    lt_of_le_not_ge inside fun e => extra (e hx)
  have hd : Module.finrank K d < Module.finrank K (Submodule.span K a.cycles.generic) :=
    lt_of_not_ge fun hh => ht.ne (Submodule.eq_of_le_of_finrank_le inside hh)
  exact Submodule.eq_of_le_of_finrank_le (a.cycleHodge.trans a.absoluteHodge) (by omega)

end Ten
end MumfordTateCycleLifting
