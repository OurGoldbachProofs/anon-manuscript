module

public import MumfordTateCycleLifting.MtlRanks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

/-- The eleven conjugacy classes are ordered by
111111, 21111, 2211, 222, 3111, 321, 33, 411, 42, 51, 6.
The traces themselves are inputs, not consequences of this arithmetic. -/
structure TraceSix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  k : ℤ

def altSix (t : TraceSix) (m : ℤ) : ℤ :=
  t.a*m^6 - 15*t.b*m^5 + (45*t.c+40*t.e)*m^4 -
    (15*t.d+120*t.f+90*t.h)*m^3 + (40*t.g+90*t.i+144*t.j)*m^2 - 120*t.k*m

inductive Shape where
  | symp | triple2 | triple4 | triple6 | quint | sept | wedge3 | wedge5
  | b5 | b6 | d6
  deriving DecidableEq

def sixTable : Shape → TraceSix
  | .symp => ⟨15,-3,3,-7,0,0,3,-1,1,0,-1⟩
  | .triple2 => ⟨125,1,1,-27,-1,1,8,-1,-1,0,0⟩
  | .triple4 => ⟨2744,-8,8,-216,-1,1,8,0,0,-1,0⟩
  | .triple6 => ⟨3375,-27,27,-343,0,0,27,-1,1,0,-1⟩
  | .quint => ⟨3125,1,1,-243,-1,1,32,-1,-1,0,0⟩
  | .sept => ⟨78125,1,1,-2187,-1,1,128,-1,-1,0,0⟩
  | .wedge3 => ⟨40,2,4,-10,1,-1,7,0,-2,0,-1⟩
  | .wedge5 => ⟨161,3,9,-21,2,0,14,-1,-3,1,0⟩
  | .b5 => ⟨91,3,3,-21,-2,0,4,-1,-1,1,0⟩
  | .b6 => ⟨140,-4,4,-28,5,-1,5,0,0,0,-1⟩
  | .d6 => ⟨35,3,3,-13,2,0,5,-1,-1,0,-1⟩

def sixthOnCube : Shape → ℤ
  | .symp => 56
  | .triple2 => 139
  | .triple4 => 2974
  | .triple6 => 3902
  | .quint => 3310
  | .sept => 80389
  | .wedge3 => 67
  | .wedge5 => 223
  | .b5 => 101
  | .b6 => 228
  | .d6 => 57

theorem sixth_trace_eval (s : Shape) :
    altSix (sixTable s) 3 = 720 * sixthOnCube s := by
  cases s <;> decide

theorem sixth_distinguishes {s t : Shape}
    (he : altSix (sixTable s) 3 = altSix (sixTable t) 3) : s = t := by
  rw [sixth_trace_eval, sixth_trace_eval] at he
  have hi : ∀ a b : Shape, sixthOnCube a = sixthOnCube b → a = b := by
    intro a b
    cases a <;> cases b <;> decide
  exact hi s t (by omega)

theorem a_five_excess (m : ℤ) :
    altSix (sixTable .wedge3) m - altSix (sixTable .symp) m =
      5*m^2*(m-1)*(5*m^3-10*m^2+7*m+22) := by
  simp only [altSix, sixTable]
  ring

theorem d_six_excess (m : ℤ) :
    altSix (sixTable .d6) m - altSix (sixTable .symp) m =
      10*m^2*(m-1)*(m-2)*(2*m-5)*(m+1) := by
  simp only [altSix, sixTable]
  ring

theorem first_detection :
    altSix (sixTable .wedge3) 1 = altSix (sixTable .symp) 1 ∧
    altSix (sixTable .wedge3) 2 = altSix (sixTable .symp) 2 + 720 ∧
    altSix (sixTable .d6) 1 = altSix (sixTable .symp) 1 ∧
    altSix (sixTable .d6) 2 = altSix (sixTable .symp) 2 ∧
    altSix (sixTable .d6) 3 = altSix (sixTable .symp) 3 + 720 := by decide

/-- Fourth invariant traces on the five cycle types 1111, 211, 22, 31, 4. -/
def altFour (m a b c d e : ℤ) : ℤ :=
  m^4*a - 6*m^3*b + 3*m^2*c + 8*m^2*d - 6*m*e

theorem symmetric_four_excess (m : ℤ) :
    altFour m 4 0 4 1 0 - altFour m 3 (-1) 3 0 (-1) =
      m * (m-1) * (m-2) * (m-3) := by
  unfold altFour
  ring

/-- For a fixed ambient dimension, the row selects a Lie dimension. -/
def lieSize (g : ℕ) : Shape → ℕ
  | .symp => g * (2*g + 1)
  | .triple2 => 9
  | .triple4 => 30
  | .triple6 => 63
  | .quint => 15
  | .sept => 21
  | .wedge3 => 35
  | .wedge5 => 99
  | .b5 => 55
  | .b6 => 78
  | .d6 => 66

theorem sixth_rank_test {S K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (a : Realizations S K V) (small large : Submodule K W) (incl : small ≤ large)
    (g : ℕ) (s t : Shape)
    (ds : Module.finrank K small = lieSize g s) (dt : Module.finrank K large = lieSize g t)
    (ts : altSix (sixTable s) 3 = 720 * (Module.finrank K a.tate : ℤ))
    (tt : altSix (sixTable t) 3 = 720 * (Module.finrank K a.hodge : ℤ))
    (bound : BoundedSupportRank a) : small = large := by
  have eq := rank_suffices a bound
  have hc := a.cycleHodge
  rw [eq] at hc
  have he := le_antisymm hc a.absoluteHodge
  rw [he] at ts
  have hd := sixth_distinguishes (ts.trans tt.symm)
  subst t
  exact Submodule.eq_of_le_of_finrank_le incl (le_of_eq (dt.trans ds.symm))

end MumfordTateCycleLifting
