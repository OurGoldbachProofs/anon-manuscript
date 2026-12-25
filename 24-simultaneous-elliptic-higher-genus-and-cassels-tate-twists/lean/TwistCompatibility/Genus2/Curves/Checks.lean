import TwistCompatibility.Genus2.Curves.Encoding

namespace TwistCompatibility.Genus2.Curves

def bounded (n : Nat) (l : List Nat) : Bool := l.all fun x => x < 2^n

def dotBits (x y : Nat) : Nat → Bool
  | 0 => false
  | n+1 => dotBits x y n ^^ (x.testBit n && y.testBit n)

def generators (E : Curve) (l : Chart) : List Nat :=
  l.pts.map fun w => pack (classes E l.p l.d w)

def localCheck (E : Curve) (l : Chart) : Bool :=
  let n := 2 * half l.p
  let m := l.rows.map (dual l.p)
  let u := generators E l
  [0,2,3,5,7,11,23,31,47,61].contains l.p &&
    bounded n (u ++ l.rows) && bounded n m && rank m == half l.p &&
    m.all fun x => l.rows.all fun y => !(dotBits x y n)

def wholeCheck (E : Curve) (l : List Chart) (d : Int) : Bool :=
  let n := 4 * (E.old.length + 2)
  let a := rows E.old l (fun p => scalar p d)
  a.length == n && bounded n a && rank a + 4 ≤ n

def validated (E : Curve) (l : List Chart) : Bool :=
  E.roots.length == 5 && E.active.length == 3 &&
  l.all (localCheck E) &&
  ((List.range 64).all fun z =>
    let a := binaryRows E l z
    a.length == 20 && bounded 20 a) &&
  ((1 :: 2 :: E.old).all fun p => wholeCheck E l (Int.ofNat p) && wholeCheck E l (-(Int.ofNat p)))

abbrev Key := Fin 2 × Fin 4 × Fin 2 × Fin 2 × Fin 2

def index (u : Key) : Nat :=
  u.1.val + 2*u.2.1.val + 8*u.2.2.1.val + 16*u.2.2.2.1.val + 32*u.2.2.2.2.val

def unpack (z : Nat) : Key :=
  (⟨z%2, by omega⟩, ⟨z/2%4, by omega⟩, ⟨z/8%2, by omega⟩, ⟨z/16%2, by omega⟩, ⟨z/32%2, by omega⟩)

theorem index_key (u : Key) : index u < 64 ∧ unpack (index u) = u := by
  rcases u with ⟨a,b,c,d,e⟩
  simp [index, unpack, Prod.mk.injEq, Fin.ext_iff]
  omega

theorem key_index (z : Nat) (h : z < 64) : index (unpack z) = z := by
  simp [index, unpack]
  omega

end TwistCompatibility.Genus2.Curves
