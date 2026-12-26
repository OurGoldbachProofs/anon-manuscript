import AffineShiftedStrip.CartierDeletion.Volume

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace AffineShiftedStrip.CartierDeletion.Truncated

/-- In the quotient by the six cubes, base-three indices range from
0 to 728. Nonnegative lifts of the entries have mass at most six.
Forty bits suffice even if every negative Laplace sign is lifted to two. -/
abbrev Linear := List (ℕ × ℕ)
def pencil : List (List Linear) :=
  let x := [(2,2),(3,2)]
  let y := [(3,2),(1,2)]
  let z := [(2,2),(3,1),(1,2)]
  let b := [(2,2),(3,1),(0,2),(1,1)]
  let w := [(2,1),(0,2),(1,1)]
  let a := [(4,1)]
  let c := [(5,1)]
  let a' := [(4,2)]
  let c' := [(5,2)]
  [[[],x,y,z,a',c],
   [x,[(2,1),(3,1)],b,w,a',c],
   [y,b,y,b,[],c'],
   [z,w,b,[(2,1),(0,1)],a,c],
   [a',a',[],a,[(3,1),(0,2),(1,2)],[]],
   [c,c,c',c,[],[(2,2),(3,1),(0,1),(1,1)]]]

theorem width : pencil.length = 6 ∧ (pencil.all fun r => r.length == 6 &&
    r.all fun l => (l.map Prod.snd).sum ≤ 6 && l.all fun t => t.1 < 6) = true ∧
    Nat.factorial 6 * (2*6)^6 < 2^40 := by decide +kernel

/-- For a run length d, the repeating low 2d bits select exponents 0,1.
Multiplication by the variable discards the last third before shifting. -/
def mask (i : ℕ) :=
  let d := 40*3^i
  (((1 <<< (40*729))-1) / ((1 <<< (3*d))-1)) * ((1 <<< (2*d))-1)

def times (l : Linear) (u : ℕ) :=
  (l.map fun (i,c) => c*((u &&& mask i) <<< (40*3^i))).sum

def laplace : List (List Linear) → List ℕ → ℕ
  | [], _ => 1
  | r :: rs, js =>
    (js.zipIdx.map fun (j,k) =>
      (1+k%2) * times r[j]! (laplace rs (js.eraseIdx k))).sum

def determinant := laplace pencil (List.range 6)
def component (u j : ℕ) := (u >>> (40*j)) % 2^40
def squareTop (u : ℕ) : ℕ :=
  ((List.range 729).map fun j => component u j * component u (728-j)).sum % 3

theorem unit : squareTop determinant = 1 := by decide +kernel

open CartierWindow
def countTotal := count 0 0 81 + count 0 1 81 + count 0 2 81 +
  count 1 0 81 + count 1 1 81 + count 1 2 81 +
  count 2 0 81 + count 2 1 81 + count 2 2 81

theorem agreement :
    squareTop determinant = (countTotal % 3) := by
  rw [unit, show countTotal = 232 from CartierWindow.residue_sum.1]

end AffineShiftedStrip.CartierDeletion.Truncated
