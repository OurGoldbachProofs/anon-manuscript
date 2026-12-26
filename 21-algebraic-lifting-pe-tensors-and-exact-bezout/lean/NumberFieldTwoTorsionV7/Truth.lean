import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

namespace NumberFieldTwoTorsionV7.Truth

abbrev Elem := Int × Int

/-- Truth table of the parity of a binary row. -/
def oddBits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r =>
    let lo := oddBits n r
    let k := 1 <<< n
    let hi := if (r >>> n) &&& 1 == 0 then lo else ((1 <<< k)-1) ^^^ lo
    lo ||| (hi <<< k)

def kernel (n : Nat) (rows : List Nat) : Nat :=
  ((1 <<< (1 <<< n))-1) ^^^ (rows.foldl (fun b r => b ||| oddBits n r) 0)

/-- Remove index zero. At most one nonzero solution may remain. -/
def small (solutions : Nat) : Bool :=
  let rest := solutions - 1
  rest &&& (rest - 1) == 0

def four (f : Nat → Bool) : Nat :=
  (f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat

def join (f : Nat → Nat) (w : Nat) : Nat :=
  f 0 + (f 1 <<< w) + (f 2 <<< (2*w)) + (f 3 <<< (3*w))

abbrev Table := List (List Nat)

def count : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (x &&& 1) + count n (x >>> 1)

def matrixMenu (n : Nat) (real dyadic odd : Table) : Nat :=
  let k := fun t : Table => fun i : Nat => kernel n (t[i]?.getD [])
  join (fun i =>
    let q := fun j : Nat =>
      let fixed := k real i &&& k dyadic j
      odd.any (fun rows => small (fixed &&& kernel n rows))
    four q + (four (fun j => q (4+j)) <<< 4)) 8

end NumberFieldTwoTorsionV7.Truth
