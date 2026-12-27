import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace HigherOrderTwists

namespace WildFour

/-- Bit j records the class 2^(j/4) (1+2(j mod 4)). -/
def mask (e i : ℕ) : ℕ :=
  [[1,3,5,15,1,15,5,9],[51,105,195,153,51,105,195,153],
    [85,15,5,255,5,15,165,255],[17,33,65,129,17,33,65,129]][e]!.getD i 0

def components (e i : ℕ) : ℕ :=
  if e=0 then 1+i%2 else if e=2 then [4,2,2,4,2,2,4,4].getD i 0 else 2

def negative (e i : ℕ) : Bool :=
  [[true,false,true,false,true,true,true,true],
   [true,true,false,false,true,true,false,false],
   [true,true,true,true,false,true,false,true],
   [false,false,true,true,false,false,true,true]][e]!.getD i false

def size (m : ℕ) : ℕ := ((List.range 8).filter (fun j => m.testBit j)).length
def dual (e i : ℕ) : ℕ := mask ((e+2)%4) (7-i)

theorem local_index : ∀ e : Fin 4, ∀ i : Fin 8,
    size (dual e i) * components e i =
      2 * components ((e.val+2)%4) (7-i.val) * 2^(e.val/2) := by decide +kernel

theorem local_duality_size : ∀ e : Fin 4, ∀ i : Fin 8,
    size (mask e i) * size (dual e i) = 8 := by decide +kernel

def hilbertBit (j k : ℕ) : ℕ :=
  ((j%4)*(k%4) + j/4*((k%4)*(k%4+1)/2) + k/4*((j%4)*(j%4+1)/2))%2

set_option maxHeartbeats 4000000 in
theorem orthogonal : ∀ e : Fin 4, ∀ i : Fin 8, ∀ j k : Fin 8,
    (mask e i).testBit j → (dual e i).testBit k → hilbertBit j k = 0 := by
  decide +kernel

theorem sign_invariant : ∀ e : Fin 4, ∀ i : Fin 8,
    negative e i = negative ((e.val+2)%4) (7-i.val) := by decide +kernel

theorem mod_eight_loss : mask 0 1 ≠ mask 0 5 ∧ negative 0 1 ≠ negative 0 5 := by
  decide +kernel

end WildFour

end HigherOrderTwists
