import NumberFieldTwoTorsion.Dyadic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace NumberFieldTwoTorsionV2.Menus
open NumberFieldTwoTorsion.Dyadic

/-- Images of two, three or four generators in the space of pairs. -/
def space (B : List Nat) : List Nat :=
  B.foldl (fun w x => w ++ w.map (· ^^^ x)) [0]

def intersections (U : List Nat) (M : List (List Nat)) : List Nat :=
  M.map fun m => ((space U).filter fun x => (space m).contains x).length

def both (U : List (Nat × Nat)) (M : List (List Nat)) : List Nat :=
  let w : List (Nat × Nat) := U.foldl (fun a b =>
    a ++ a.map fun p => (p.1 ^^^ b.1,p.2 ^^^ b.2)) [(0,0)]
  M.flatMap fun m => M.map fun n =>
    (w.filter fun p => (space m).contains p.1 && (space n).contains p.2).length

def r7 : List (List Nat) :=
  [[3, 16, 32, 192], [2, 16, 32, 128], [1, 16, 32, 64], [1, 16, 32, 64], [16, 39, 71, 128], [16, 38, 70, 134], [16, 37, 64, 128], [16, 36, 64, 132]]

theorem count_r7 :
    intersections [3, 12, 48, 192] r7 = [8, 2, 2, 2, 2, 2, 2, 2] := by
  decide +kernel

def r14 : List (List Nat) :=
  [[15, 54, 70, 135], [14, 54, 70, 151], [29, 39, 71, 128], [28, 39, 71, 140], [27, 44, 76, 139], [26, 45, 77, 128], [9, 38, 86, 151], [8, 38, 86, 135]]

theorem count_r14 :
    intersections [7, 8, 112, 128] r14 = [8, 2, 2, 2, 2, 2, 2, 8] := by
  decide +kernel

def r21 : List (List Nat) :=
  [[30, 46, 64, 128], [15, 48, 64, 144], [28, 44, 76, 128], [13, 48, 80, 144], [10, 32, 80, 128], [27, 32, 75, 139], [8, 32, 64, 128], [25, 32, 64, 137]]

theorem count_r21 :
    intersections [2, 8, 32, 128] r21 = [2, 2, 2, 2, 8, 2, 8, 2] := by
  decide +kernel

def i2 : List (List Nat) :=
  [[8, 38, 86, 135], [9, 38, 86, 151], [26, 45, 77, 128], [27, 44, 76, 139], [28, 39, 71, 140], [29, 39, 71, 128], [14, 54, 70, 151], [15, 54, 70, 135]]

theorem count_i2 :
    intersections [7, 8, 112, 128] i2 = [8, 2, 2, 2, 2, 2, 2, 8] := by
  decide +kernel

def i1 : List (List Nat) :=
  [[16, 32, 65, 130], [16, 33, 64, 132], [1, 2, 16, 32], [1, 2, 16, 32], [1, 16, 36, 64], [1, 16, 36, 64], [1, 16, 38, 70], [1, 16, 38, 70]]

theorem count_i1 :
    intersections [2, 8, 32, 128] i1 = [4, 1, 4, 4, 1, 1, 1, 1] := by
  decide +kernel

def i3 : List (List Nat) :=
  [[16, 34, 68, 128], [16, 34, 68, 129], [2, 4, 16, 128], [2, 4, 16, 129], [16, 37, 71, 132], [16, 37, 71, 133], [16, 39, 66, 134], [16, 39, 66, 135]]

theorem count_i3 :
    intersections [2, 8, 32, 128] i3 = [4, 2, 4, 2, 1, 2, 1, 2] := by
  decide +kernel

/-- Six inert fields use the same ordered local table for the rational roots 0,1,-1. -/
theorem inert_six (d : Nat) (_hd : d ∈ [3,11,19,43,67,163]) :
    intersections [2,8,32,128] i3 = [4,2,4,2,1,2,1,2] := count_i3

def rational : List (List Nat) := [[8, 18, 32], [8, 18, 33], [2, 8, 32], [2, 8, 33]]

theorem split_33 :
    both [(3, 3), (4, 4), (24, 24), (32, 32)] rational =
      [2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2] := by
  decide +kernel

theorem split_161 :
    both [(2, 2), (4, 4), (6, 2), (16, 16), (32, 32), (48, 16)] rational =
      [8, 4, 4, 2, 4, 2, 2, 1, 4, 2, 8, 4, 2, 1, 4, 2] := by
  decide +kernel

theorem split_7 :
    both [(2, 2), (7, 3), (3, 7), (16, 16), (56, 24), (24, 56)] rational =
      [8, 4, 4, 2, 4, 2, 2, 1, 4, 2, 8, 4, 2, 1, 4, 2] := by
  decide +kernel

/-- Two real choices. The dyadic scalars are -1 and 2.
The first real equation equates the two signs and the other kills the second. -/
def sizes (M : List (List Nat)) : List Nat :=
  intersections [18,4,32] M ++ intersections [2,4,32] M

def twice : List (List Nat) := [[15, 22, 36], [6, 25, 35], [4, 17, 34], [13, 17, 39]]

theorem local_pair :
    sizes rational = [4,2,2,1,2,1,4,2] ∧ sizes twice = [4,1,2,2,2,2,4,1] := by
  decide +kernel

def excess (M : List (List Nat)) (i : Fin 8) := Nat.log2 ((sizes M)[i.val]?.getD 0)

theorem at_one (i : Fin 8) : 1 ≤ excess rational i + excess twice i := by
  fin_cases i <;> decide +kernel

def total (M : List (List Nat)) (i j k : Fin 8) :=
  excess M i + excess M j + excess M k

theorem incompatible (i j k : Fin 8) :
    ¬ (total rational i j k ≤ 1 ∧ total twice i j k ≤ 1) := by
  have h := at_one i
  have h' := at_one j
  have h'' := at_one k
  unfold total
  omega

def trials : List (Fin 8) := List.finRange 8

def volume (M : List (List Nat)) : Nat :=
  ((trials.flatMap fun i => trials.flatMap fun j => trials.map fun k => total M i j k).filter
    (· ≤ 1)).length

theorem volume_pair : volume rational = 56 ∧ volume twice = 56 := by
  decide +kernel

theorem empty_r2 :
    ((0xaaeefa00 : Nat) &&& 0xafbbaa &&& 0xaf00aaee &&& 0xbbaa00fa) = 0 := by
  decide +kernel

theorem empty_r5 :
    ((0xeb00aabb : Nat) &&& 0xaabbbe00 &&& 0x7fdf5f &&& 0xeeaa00be) = 0 := by
  decide +kernel

theorem empty_r3 :
    ((0xdeedcc : Nat) &&& 0xccedde00 &&& 0xbfbb00fb &&& 0xed00ccde) = 0 := by
  decide +kernel

theorem empty_i3 :
    ((0xf0 : Nat) &&& 0x6a &&& 0x9a) = 0 := by
  decide +kernel

theorem empty_i1 :
    ((0x6a : Nat) &&& 0x9a &&& 0xf1) = 0 := by
  decide +kernel

theorem empty_r14 :
    ((0x3d3d00 : Nat) &&& 0x3e00003e) = 0 := by
  decide +kernel

end NumberFieldTwoTorsionV2.Menus
