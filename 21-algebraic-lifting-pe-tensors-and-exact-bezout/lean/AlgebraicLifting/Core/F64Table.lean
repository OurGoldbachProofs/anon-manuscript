/-!
# Six-bit certificate for the two sparse rows

The first table lists the powers of the residue of X, in ascending powers
of X from bit 0 through bit 5. The transition and the three coefficient
tables are checked by kernel reduction. This file uses only Lean's prelude.
-/
namespace AlgebraicLifting.Core.F64.Table

def powers : List Nat :=
  [1,2,4,8,16,32,3,6,12,24,48,35,5,10,20,40,19,38,15,30,60,
   59,53,41,17,34,7,14,28,56,51,37,9,18,36,11,22,44,27,54,47,29,
   58,55,45,25,50,39,13,26,52,43,21,42,23,46,31,62,63,61,57,49,33]

def word (n : Nat) := powers[n % 63]'(by change n % 63 < 63; omega)

theorem transition : ∀ j : Fin 63,
    let a := word j.val
    let b := word (j.val+1)
    b.testBit 0 = a.testBit 5 ∧
    b.testBit 1 = (a.testBit 0 ^^ a.testBit 5) ∧
    b.testBit 2 = a.testBit 1 ∧ b.testBit 3 = a.testBit 2 ∧
    b.testBit 4 = a.testBit 3 ∧ b.testBit 5 = a.testBit 4 ∧ a < 64 := by
  decide +kernel

def line (c b : Nat) := word c ^^^ word (c+b) ^^^ word (c+b+b)

def square (c a b : Nat) := line c b ^^^ line (c+a) b ^^^ line (c+a+a) b

def shift (a : Nat) (i : Fin 3) := a + 21 * (3 - i.val)

def cell (k i j : Fin 3) :=
  if k = 0 then square 9 (shift 1 i) (shift 3 j)
  else if k = 1 then square 27 (shift 62 i) (shift 60 j)
  else square 0 (shift 58 i) (shift 1 j)

/-- The other row exchanges the two exponents. The coefficient of
the linear term in each row is one. -/
def bytes : List Nat :=
  [13,12,10,40,27,55,16,14,9,
   63,45,57,11,59,44,16,42,3,
   47,6,61,42,60,24,2,37,60]

def coefficient (k i j : Fin 3) :=
  bytes[9*k.val + 3*i.val + j.val]'(by change 9*k.val + 3*i.val + j.val < 27; omega)

theorem checked : ∀ k i j : Fin 3,
    cell k i j = coefficient k i j ∧ 0 < coefficient k i j ∧ coefficient k i j < 64 := by
  decide +kernel

theorem nonzero_cover : ∀ a : Fin 64, a.val = 0 ∨ ∃ i : Fin 63, a.val = word i.val := by
  decide +kernel

/-- After dividing by the two representatives, both coordinates are
21st roots. The same test applies on each of the nine labels. -/
def residual (u v : Fin 21) :=
  word (3*u.val) ^^^ word (27+6*u.val) ^^^ word (6*v.val) ^^^ word 9

def accept (jump : Bool) (u v : Fin 21) :=
  (residual u v == (if jump then 2 else 0)) && (residual v u == 0)

def listed (u v : Fin 21) : Bool :=
  (u == 6 && v == 6) || (u == 9 && v == 18) ||
  (u == 12 && v == 12) || (u == 18 && v == 9)

theorem census : ∀ u v : Fin 21, residual u v < 64 ∧
    accept false u v = listed u v ∧ accept true u v = false := by
  decide +kernel

end AlgebraicLifting.Core.F64.Table
