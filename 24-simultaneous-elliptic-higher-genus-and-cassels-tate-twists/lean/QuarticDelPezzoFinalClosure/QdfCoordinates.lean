module
public import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdf

/-- Bits 0,1,2,3,4 refer to the singleton and the two pairs. -/
def has (x i : ℕ) : Bool := x.testBit i
def marks (x : ℕ) : Bool := (List.range 5).foldl (fun t i => t ^^ has x i) false
def ray (i : ℕ) := 31 ^^^ (1 <<< i)
def inertia (i x : ℕ) : ℕ := if has x i then ray i else 0
def first (x : ℕ) := has x 1 ^^ has x 2
def second (x : ℕ) := has x 3 ^^ has x 4
def graph (x : ℕ) : ℕ := inertia 1 x ^^^ inertia 3 x ^^^ inertia 4 x
def admissible (z : ℕ) := !marks z && !has z 1 && !second z && first z

theorem normalized :
    ((List.range 32).filter admissible) = [5,29] := by decide

/-- The input vectors for potential switches use either inertia
or Frobenius. Both possibilities for the ramified character are included. -/
theorem extra_switch : ∀ z : Fin 32, admissible z.val = true →
    let u := z.val ^^^ 6
    first u = true ∧ second u = false ∧
    ((u ^^^ ray 1 = 30) ∨
      ∀ a : Bool, ((graph u ^^^ (if a then u else 0)) ^^^
        (if a then u else 0)) ^^^ ray 1 = 24) := by decide

theorem two_switches :
    ∀ x y : Bool, ∃ b c : Bool, (x ^^ b ^^ c) = false ∧ (y ^^ b) = true := by decide

def rotate (x : ℕ) := (x &&& 1) ||| ((x &&& 14) <<< 1) ||| ((x &&& 16) >>> 3)
def tau1 (x : ℕ) := (x &&& 1) ||| ((x &&& 10) <<< 1) ||| ((x &&& 20) >>> 1)
def tau2 (x : ℕ) := (x &&& 1) ||| ((x &&& 6) <<< 2) ||| ((x &&& 24) >>> 2)
def klein := [tau1,tau2,tau1 ∘ tau2]
def scalar (x : ℕ) : Bool := x == 0 || x == 30
def valid (x : ℕ) : Bool := !marks x && !has x 0 && x != 0

/-- In the even five-coordinate space the kernel of rotation minus
the identity is the fixed line. The quotient for a double swap is
identified with its image. -/
theorem permutation_kernels : ∀ x : Fin 32, marks x = false →
    (rotate x = x.val ↔ scalar x = true) ∧
    (tau1 x = x.val ↔ x.val ∈ [0,6,24,30]) ∧
    (scalar (x.val ^^^ tau1 x) = true ↔ has x 0 = false) := by decide

theorem free_change :
    (((List.range 32).filter (fun x => !marks x)).map (fun x => x ^^^ tau1 x)
      |>.eraseDups) = [0,6,24,30] := by decide

def separation (w z v : ℕ) : Bool :=
  klein.any fun t => (w ^^^ t w == 30) && !scalar (v ^^^ z ^^^ t z)

/- Choose the commutator so it detects the surviving class but does
not cancel the new value modulo the fixed line. -/
set_option maxHeartbeats 2000000 in
theorem independent :
    ([6,10,12,18,20,24] : List ℕ).all (fun w =>
      ((List.range 32).filter fun z => !marks z).all fun z =>
        [6,24].all fun v => separation w z v) = true := by decide

def differences (p : ℕ → ℕ) (u : ℕ) :=
  (((List.range 32).filter fun x => !marks x && !marks (x &&& u)).map
    (fun x => x ^^^ p x)).eraseDups

set_option maxHeartbeats 2000000 in
theorem hyperplanes :
    ((List.range 32).filter valid).all (fun u =>
       (differences rotate u).length == 4 &&
       (klein.any fun p => (differences p u).length == 4) == (u != 30)) = true := by decide


/-- In coordinates (full mask plus short mask, short mask) the first bit
must be one. Let r indicate the shifted representative. On the shifted
branch the short-mask increment due to the compulsory word is arbitrary.
If the fixing element also changes the first bit, its product-inertia word
can be used there without changing the boundary rank. -/
def choiceOK (x y k f r j l : Bool) : Prop :=
    (l = true → r = true) ∧
    (x ^^ r ^^ (f && !r && j) ^^ (f && l)) = true ∧
    (y ^^ (r && k) ^^ j) = true

theorem branch_choice : ∀ x y k f : Bool, ∃ r j l, choiceOK x y k f r j l := by
  unfold choiceOK
  decide

/-- The two mandatory marker commutators send the torsion coordinates
to 6 and 24. The extra commutator uses split inertia with fixed
boundary values. Its contribution to the class cancels the first mark. -/
def swapA (x : ℕ) := (x &&& 25) ||| ((x &&& 2) <<< 1) ||| ((x &&& 4) >>> 1)
def swapB (x : ℕ) := (x &&& 7) ||| ((x &&& 8) <<< 1) ||| ((x &&& 16) >>> 1)

theorem boundary_check : ∀ z : Fin 32, admissible z.val = true →
    (ray 1 ^^^ swapA (ray 1)) = 6 ∧ (ray 3 ^^^ swapB (ray 3)) = 24 ∧
    (z.val ^^^ swapA z) = 6 ∧
    (z.val ^^^ 6 ^^^ swapA (z.val ^^^ 6)) = 6 ∧
    swapB z = z.val ∧ swapB (z.val ^^^ 6) = (z.val ^^^ 6) ∧
    graph 6 = ray 1 ∧ graph 24 = 24 := by decide

end Qdf
