module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

namespace Cayley

abbrev I := Fin 8
abbrev Blade := List I × Bool

/-- Sorted exterior basis, with true indicating a minus sign. -/
def phi : List Blade :=
  [([1,2,3],false), ([1,4,5],false), ([1,6,7],false), ([2,4,6],false),
   ([2,5,7],true), ([3,4,7],true), ([3,5,6],true)]

def psi : List Blade :=
  phi.map (fun t => (0 :: t.1, t.2)) ++
  [([4,5,6,7],false), ([2,3,6,7],false), ([2,3,4,5],false), ([1,3,5,7],false),
   ([1,3,4,6],true), ([1,2,5,6],true), ([1,2,4,7],true)]

structure Monomial where
  p : I → I
  neg : I → Bool

def inversions : List I → ℕ
  | [] => 0
  | i :: l => (l.filter (fun j => j < i)).length + inversions l

def put (i : I) : List I → List I
  | [] => [i]
  | j :: t => if i ≤ j then i :: j :: t else j :: put i t

def act (T : Monomial) (b : Blade) : Blade :=
  let l := b.1.map T.p
  (l.foldr put [], b.2 ^^ decide ((inversions l + (b.1.filter T.neg).length) % 2 = 1))

def volume : Blade := ([0,1,2,3,4,5,6,7],false)

/-- A signed permutation preserving the volume has determinant one.
For the seven-dimensional test it must also fix the zeroth vector. -/
def special (eight : Bool) (T : Monomial) : Bool :=
  act T volume == volume && (eight || (T.p 0 == 0 && !T.neg 0))

def preserves (eight : Bool) (T : Monomial) : Bool :=
  let w := if eight then psi else phi
  w.all (fun b => w.contains (act T b))

def H (eight : Bool) (T : Monomial) : Prop := special eight T ∧ preserves eight T

def rotate : Monomial :=
  ⟨![0,2,4,6,3,1,7,5], fun _ => false⟩

def swap : Monomial :=
  ⟨![1,0,3,2,5,4,7,6], fun _ => false⟩

def diag (k : ℕ) : Monomial := ⟨id, fun i => i.val.testBit k⟩

def kick : Monomial := ⟨id, fun i => i == 1 || i == 2⟩

theorem rotation (e : Bool) : H e rotate := by
  unfold H
  cases e <;> decide

theorem translation : H true swap := by unfold H; decide

theorem characters (e : Bool) :
    H e (diag 0) ∧ H e (diag 1) ∧ H e (diag 2) := by
  unfold H
  cases e <;> decide

theorem proper (e : Bool) : special e kick = true ∧ ¬ H e kick := by
  unfold H
  cases e <;> decide

theorem bits : ∀ i j : I, (diag 0).neg i = (diag 0).neg j →
    (diag 1).neg i = (diag 1).neg j → (diag 2).neg i = (diag 2).neg j → i = j := by decide

def Active (e : Bool) (i : I) : Prop := e = true ∨ i ≠ 0

/-- These are both the commutant and bilinear invariance equations
for signed orthogonal matrices. -/
def Invariant (e : Bool) (M : I → I → ℚ) : Prop :=
  ∀ T, H e T → ∀ i j, Active e i → Active e j →
    M (T.p i) (T.p j) = if T.neg i = T.neg j then M i j else -M i j

theorem off_diagonal {e : Bool} {M : I → I → ℚ} (hm : Invariant e M)
    (i j : I) (hi : Active e i) (hj : Active e j) (hne : i ≠ j) : M i j = 0 := by
  by_contra h
  have seen : ∀ k, H e (diag k) → (diag k).neg i = (diag k).neg j := by
    intro k hk
    by_contra hh
    have hu := hm _ hk i j hi hj
    rw [ite_eq_right hh] at hu
    change M i j = -M i j at hu
    exact h (by linarith)
  obtain ⟨a,b,c⟩ := characters e
  exact hne (bits i j (seen 0 a) (seen 1 b) (seen 2 c))

theorem diagonal {e : Bool} {M : I → I → ℚ} (hm : Invariant e M)
    (i : I) (hi : Active e i) : M i i = M 1 1 := by
  have hr (j : I) (hj : j ≠ 0) : M (rotate.p j) (rotate.p j) = M j j := by
    simpa only [ite_true] using hm _ (rotation e) j j (.inr hj) (.inr hj)
  have h2 : M 2 2 = M 1 1 := hr 1 (by decide)
  have h4 : M 4 4 = M 1 1 := (hr 2 (by decide)).trans h2
  have h3 : M 3 3 = M 1 1 := (hr 4 (by decide)).trans h4
  have h6 : M 6 6 = M 1 1 := (hr 3 (by decide)).trans h3
  have h7 : M 7 7 = M 1 1 := (hr 6 (by decide)).trans h6
  have h5 : M 5 5 = M 1 1 := (hr 7 (by decide)).trans h7
  fin_cases i
  · have he : e = true := hi.resolve_right (by decide)
    subst e
    exact (hm _ translation 0 0 (.inl rfl) (.inl rfl)).symm
  · rfl
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem scalar {e : Bool} {M : I → I → ℚ} (hm : Invariant e M) :
    ∃ c : ℚ, ∀ i j, Active e i → Active e j → M i j = if i = j then c else 0 := by
  refine ⟨M 1 1, fun i j hi hj => ?_⟩
  split
  · subst j
    exact diagonal hm i hi
  · exact off_diagonal hm i j hi hj ‹i ≠ j›

theorem tensor_degrees :
    phi.length = 7 ∧ psi.length = 14 ∧
    (∀ b ∈ phi, b.1.length = 3 ∧ b.1.Nodup) ∧
    (∀ b ∈ psi, b.1.length = 4 ∧ b.1.Nodup) := by decide

end Cayley

end MumfordTateCycleLifting
