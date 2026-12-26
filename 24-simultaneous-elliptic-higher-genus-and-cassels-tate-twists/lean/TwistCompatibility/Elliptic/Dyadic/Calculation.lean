import TwistCompatibility.Elliptic.Boundary.Profiles
import TwistCompatibility.Elliptic.Descent

namespace TwistCompatibility.Elliptic.Dyadic
open Boundary (Codes profile adjoin)

def baseline : Codes := [4,32,67,152]

def spanCodes : Codes := baseline.foldr adjoin [0]

def membership (s : Codes) : Nat := s.foldr (fun x m => 2^x ||| m) 0

/-- The exponent of the intersection size, before applying any label shift. -/
def exponent (s : Codes) : Nat :=
  (s.filter (membership spanCodes).testBit).eraseDups.length.log2

def row (i : Nat) : List Nat := (profile i).map exponent

/-- The two words record exactly ranks zero and one, respectively. -/
abbrev Masks := Nat × Nat

def pack (p : Nat → Bool) : Nat :=
  (List.range 8).foldr (fun l m => (if p l then 1 else 0) + 2*m) 0

def encode (p : Nat → Nat → Bool) : Masks := (pack (p 0), pack (p 1))

def shifted (a : List Nat) (t : Nat) : Masks :=
  encode fun r l => a[t ^^^ l]? == some r

def joint (x y : Masks) : Bool :=
  ((x.1 ||| x.2) &&& (y.1 ||| y.2)) != 0

def full (x y : Masks) : Bool :=
  (x.1 &&& y.1) != 0 && (x.1 &&& y.2) != 0 &&
  (x.2 &&& y.1) != 0 && (x.2 &&& y.2) != 0

/-- Profile number 2j+o ranges over the type j and negative real order o. -/
def profiles := (List.range 112).map row

/-- Group equal rows. The permutation proof preserves multiplicities and checks
every entry against the subspaces generated above. -/
def groups : List (List Nat × Nat) :=
  [([2,0,1,1,1,1,0,2],2),
   ([2,0,1,1,1,0,0,1],2),
   ([0,1,0,0,1,0,0,0],2),
   ([0,1,0,0,0,0,1,1],2),
   ([1,0,1,0,0,0,0,1],2),
   ([1,0,1,0,0,1,0,0],2),
   ([0,1,0,0,1,0,1,0],2),
   ([0,1,0,0,0,0,0,1],2),
   ([1,0,1,1,0,0,0,1],2),
   ([1,0,1,1,0,1,0,2],2),
   ([0,0,0,1,1,0,1,1],2),
   ([0,0,0,1,0,1,0,2],2),
   ([2,0,0,0,1,0,0,0],2),
   ([2,0,0,0,1,1,1,1],2),
   ([1,0,0,0,2,0,0,0],2),
   ([1,0,0,0,1,1,1,1],2),
   ([2,0,0,1,1,0,0,1],11),
   ([2,0,0,1,1,1,1,2],11),
   ([1,0,0,1,2,0,0,1],11),
   ([1,0,0,1,1,1,1,2],11),
   ([2,1,0,1,1,0,1,2],1),
   ([2,1,0,1,1,0,0,1],1),
   ([0,2,0,0,1,1,0,1],1),
   ([0,2,0,0,0,1,1,0],1),
   ([1,0,0,0,0,0,0,1],1),
   ([1,0,0,0,0,1,1,0],1),
   ([1,1,1,0,2,0,0,0],1),
   ([1,1,1,0,1,0,0,1],1),
   ([1,0,0,1,0,0,1,1],1),
   ([1,0,0,1,0,1,0,2],1),
   ([1,1,0,0,0,1,1,0],1),
   ([1,1,0,0,0,2,0,1],1),
   ([0,1,1,0,1,1,0,0],1),
   ([0,1,1,0,0,2,0,1],1),
   ([0,0,1,1,1,0,0,1],1),
   ([0,0,1,1,0,1,0,2],1),
   ([2,0,0,2,1,0,0,2],5),
   ([2,0,0,2,1,1,1,3],5),
   ([1,0,0,2,2,0,0,2],5),
   ([1,0,0,2,1,1,1,3],5)]

def ungroup := groups.flatMap fun a => List.replicate a.2 a.1

def offsetsFor (x y : List Nat) :=
  ((List.range 8).filter fun t => full (shifted x 0) (shifted y t)).length

def groupedCount :=
  (groups.map fun a => a.2 * (groups.map fun b => b.2 * offsetsFor a.1 b.1).sum).sum

end TwistCompatibility.Elliptic.Dyadic
