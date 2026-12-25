import TwistCompatibility.Genus2.Family.PointInputs
import TwistCompatibility.Genus2.Family.PencilRows

namespace TwistCompatibility.Genus2.Local.Trees
open Curves

/-- l = 0 denotes a star. Positive l denotes an edge with a depth on each side. -/
structure Shape where
  p : Nat
  l : Nat
  ds : List Nat
  t : Nat
  deriving DecidableEq

def stars (p : Nat) : List (List Nat) :=
  let s := [1,2]
  (if p == 3 then [] else [[],[1],[2]]) ++
    (s.flatMap fun a => s.map fun b => [a,b]) ++
    (s.flatMap fun a => s.flatMap fun b => s.map fun c => [a,b,c])

def suite (p : Nat) : List Shape :=
  (stars p).flatMap (fun d => [⟨p,0,d,0⟩,⟨p,0,d,1⟩]) ++
    ([0,1,2].flatMap fun i => [0,1,2].flatMap fun j =>
      [1,2].flatMap fun l => [⟨p,l,[i,j],0⟩,⟨p,l,[i,j],1⟩])

def Shape.r (s : Shape) : Nat :=
  if s.l == 0 then (if s.t == 0 then min 2 s.ds.length else 4)
  else (if (s.t+s.l)%2 == 1 then 2 else min 1 s.ds[0]!) +
       (if s.t == 1 then 2 else min 1 s.ds[1]!)

def Shape.lead (s : Shape) : Int := (s.p : Int)^s.t

def Shape.branch (s : Shape) : List Int :=
  if s.l == 0 then
    (List.range (max 3 (5-s.ds.length))).flatMap fun i =>
      if i < s.ds.length then [(i : Int),(i : Int) + (s.p : Int)^s.ds[i]!]
      else [(i : Int)]
  else
    let p : Int := s.p
    [0,p^s.l,p^s.l*(1+p^s.ds[0]!),1,1+p^s.ds[1]!]

/-- Move the last of six leaves to infinity, retaining the scalar. -/
def Shape.model (s : Shape) : Curve :=
  let a := s.branch
  if s.ds.length == 3 then
    let b := a[5]!
    let v := (a.take 5).map fun x => b - x
    let m : Int := ((v.map Int.natAbs).foldr Nat.lcm 1 : Nat)
    ⟨v.map (fun x => m / (-x)),s.lead*m*v.prod,[],[]⟩
  else ⟨a,s.lead,[],[]⟩

def Shape.left (s : Shape) : Curve :=
  ⟨s.branch.take 3,s.lead*s.branch[3]!*s.branch[4]!,[],[]⟩

def Shape.right (s : Shape) : Curve := ⟨0 :: s.branch.drop 3,s.lead,[],[]⟩

structure Sample where
  pts : List Point
  rows : List Nat

def pt (x : Int) : Point := ⟨x,1,0,0,1,0⟩
def blank : Sample := ⟨[],[]⟩

structure Frame where
  curve : Sample
  a : Sample
  b : Sample

structure Test where
  shape : Shape
  ns : Int
  first : Frame
  last : Frame
  base : List Nat
  change : List Nat

def compress (n : Nat) (z : List Nat) : Nat :=
  if n == 4 then pack z else
    (z[0]! &&& 1) + 2*(z[1]! &&& 1) + 2*(z[0]! &&& 2) + 4*(z[1]! &&& 2)

def Sample.chart (p : Nat) (d : Int) (a : Sample) : Chart := ⟨p,d,a.pts,a.rows⟩

/-- Integer Hensel data certify the point before any span test. -/
def check (n p : Nat) (E : Curve) (d : Int) (w : Sample) : Bool :=
  E.roots.length == n+1 && w.pts.length == n && bounded (2*n) w.rows &&
    rank w.rows == n && SquareClass.readable E (w.chart p d) &&
    w.pts.all (fun x => pointOK E p d x) &&
    (w.pts.map (fun x => compress n (classes E p d x))) == w.rows

def triple (a : Bool) (x : Nat) : Nat :=
  let h := parity (x &&& 7)
  if a then (x &&& 3) ^^^ (3*h) else h + ((x &&& 8) >>> 2)

def projectTriple (a : Bool) (x : Nat) := triple a x + 4*triple a (x >>> 4)

def splitCheck (s : Shape) (d : Int) (f : Frame) : Bool :=
  check 2 s.p s.left d f.a && check 2 s.p s.right d f.b &&
  rank (f.a.rows ++ f.curve.rows.map (projectTriple true)) == 2 &&
  rank (f.b.rows ++ f.curve.rows.map (projectTriple false)) == 2

def bs : List Nat := [3,12,15]

def Shape.nil (s : Shape) (x : Nat) :=
  sumBits ((List.range s.ds.length).map fun i =>
    if s.ds[i]! % 2 == 1 && parity (weil bs[i]! &&& x) == 1 then bs[i]! else 0)

def Shape.side (s : Shape) (d : Int) (i : Nat) :=
  scalar s.p (d * (((List.range 5).filter fun j => j/2 != i).map
    (fun j => (i : Int) - s.branch[j]!)).prod)

def unitCheck (s : Shape) (d : Int) (x : Nat) : Bool :=
  let u := x &&& 15
  let v := x >>> 4
  let y := fun i => parity (weil bs[i]! &&& u)
  if s.ds.length == 3 then
    if scalar s.p d == 1 then v == s.nil u
    else ((v &&& 3) == 0 || (v &&& 3) == 3) && (v >>> 2 == 0 || v >>> 2 == 3) &&
      y 0 == 0 && y 1 == 0 && y 2 == 0
  else
    v >>> (2*s.ds.length) == 0 && (List.range s.ds.length).all fun i =>
      let w := (v >>> (2*i)) &&& 3
      (w == 0 || w == 3) &&
        if s.side d i == 0 then y i == 0 else w == 3*(s.ds[i]! &&& y i)

def frameCheck (s : Shape) (d : Int) (f : Frame) : Bool :=
  check 4 s.p s.model d f.curve &&
  lagrangian s.p f.curve.rows &&
  if s.l != 0 then splitCheck s d f
  else if s.t == 0 then f.curve.rows.all (unitCheck s d) else true

def graphCheck (w : Test) : Bool :=
  let I := [1,2,4,8]
  let endCols := w.base.zipWith (· ^^^ ·) w.change
  Pencil.matchSpace (graph w.base) w.first.curve.rows &&
  Pencil.matchSpace (graph endCols) w.last.curve.rows &&
  w.change.map (lin w.change) == I &&
  (w.shape.l != 0 || w.change == I.map (fun i => i ^^^ w.shape.nil i))

def Test.ok (w : Test) : Bool :=
  let s := w.shape
  scalar s.p w.ns == 1 && frameCheck s 1 w.first && frameCheck s w.ns w.last &&
    rank (w.first.curve.rows ++ w.last.curve.rows) == 4+s.r &&
    (s.r != 4 || graphCheck w)

end TwistCompatibility.Genus2.Local.Trees
