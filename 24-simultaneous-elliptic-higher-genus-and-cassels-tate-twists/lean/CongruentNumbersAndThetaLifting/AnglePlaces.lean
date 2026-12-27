module
public import CongruentNumbersAndThetaLifting.MonskyCertificates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

/-- Bits for -1,5,2 in the local square class group. -/
def unitCode (a : ℕ) : ℕ :=
  if a%8=1 then 0 else if a%8=3 then 3 else if a%8=5 then 2 else 1

def localCode (a : ℕ) : ℕ → ℕ
  | 0 => if a%2=0 then 64 else unitCode a
  | t+1 => if a%2=1 then unitCode a else localCode (a/2) t ^^^ 4

def dyadic (a : ℕ) := localCode a 8

def differenceCode (a b : ℕ) : ℕ :=
  if a < b then dyadic (b-a) ^^^ 1 else dyadic (a-b)

def rootColumns (h k : ℕ) : List ℕ :=
  let a := dyadic h
  let b := dyadic k
  [(a ^^^ b)+8*(a ^^^ 1), a+8*(a ^^^ differenceCode h k)]

def extraColumns (h k : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filterMap fun x =>
    let a := dyadic x
    let b := differenceCode x (4*h)
    let c := differenceCode x (4*k)
    if a < 8 ∧ b < 8 ∧ c < 8 ∧ a ^^^ b ^^^ c = 0 then some (a+8*b) else none

def angleSpan (h k : ℕ) (xs : List ℕ) : List ℕ :=
  (sums₂ (rootColumns h k ++ extraColumns h k xs)).eraseDups

def seedUnit (ν t u : ℕ) : ℕ :=
  if ν = 0 then (if t ≥ 4 ∨ u%4=1 then 3 else 1)
  else if t = 1 then (if u=1 then 5 else if u=3 then 1 else if u=5 then 3 else 7)
  else if t = 2 then (if u=1 then 3 else if u=3 then 5 else 1)
  else 3

def seedTest (ν t u : ℕ) : Bool :=
  let d := seedUnit ν t u
  let h := 2^(ν+t)*d*u
  let k := 2^ν*d
  let xs := if ν=1 then [12,28] else if t=1 then [5] else [5,8,24]
  let L := angleSpan h k xs
  L.length == 8 && L.all fun x => x < 64 && (x == 0 || !([4,8,12,32,36,40,44].contains x))

def unitRow (ν t : ℕ) := [1,3,5,7].all (seedTest ν t)

theorem units_ordinary :
    unitRow 0 1 = true ∧ unitRow 0 2 = true ∧ unitRow 0 3 = true ∧
    unitRow 0 4 = true := by decide +kernel

theorem units_doubled :
    unitRow 1 1 = true ∧ unitRow 1 2 = true ∧ unitRow 1 3 = true := by decide +kernel

/-- The three parity bits apply to a positive twist prime to six.
Bit two is the right angle and bit zero is the obtuse angle. -/
def signs24 (r : ℕ) : ℕ :=
  (if r%8 ∈ [5,7] then 4 else 0) +
  (if r%24 ∈ [11,13,17,23] then 2 else 0) +
  (if r%24 ∈ [5,17,19,23] then 1 else 0)

theorem all_parities : [1,19,11,17,7,5,13,23].map signs24 = List.range 8 := by
  decide +kernel

theorem angle_specialization (n : ℚ) :
    (∀ x y, OnCubic (2*n) n x y ↔ y^2=x*(x+3*n)*(x-n)) ∧
    (∀ x y, OnCubic (2*n) (-n) x y ↔ y^2=x*(x+n)*(x-3*n)) ∧
    (∀ x y, OnCubic n 0 x y ↔ y^2=x^3-n^2*x) := by
  unfold OnCubic
  refine ⟨?_,?_,?_⟩ <;> intro x y <;> ring_nf

theorem equilateral_triangle : Nonempty (Triangle 2 1) :=
  ⟨⟨2,2,2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

#print axioms units_ordinary
#print axioms units_doubled
#print axioms all_parities
#print axioms angle_specialization
#print axioms equilateral_triangle

end CongruentNumbersAndThetaLifting
