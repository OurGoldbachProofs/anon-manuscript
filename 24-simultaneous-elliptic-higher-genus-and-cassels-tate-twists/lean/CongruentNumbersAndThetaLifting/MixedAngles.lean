module
public import CongruentNumbersAndThetaLifting.AnglePlaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CongruentNumbersAndThetaLifting

/-- Sign 0 denotes the right angle, 1 the acute angle and 2 the obtuse
angle. Column i has value 2^(i mod 2) 3^((i/2) mod 2) with sign bit 2. -/
def classTwo (i : ℕ) := 4*(i%2) ^^^ (3*(i/2%2)) ^^^ (i/4%2)
def classThree (i : ℕ) := 2*(i/2%2) + ((i%2) ^^^ (i/4%2))

def threeTest (n sign a b : ℕ) : Bool :=
  if sign = 0 then true else
  let x := classThree a
  let y := classThree b
  let inner := if sign=1 then x else y
  let outer := if sign=1 then y else x
  let e := if sign=1 then (if n%3=1 then 1 else 0) else (if n%3=2 then 1 else 0)
  outer == (inner/2)*e

/-- Number of old columns surviving the real, dyadic and ternary tests.
The variable prime has been removed by the two rational root columns. -/
def oldCount (n sign : ℕ) : ℕ :=
  let h := if sign = 0 then 2*n else 4*n
  let k := if sign = 1 then 3*n else n
  let xs := angleSpan h k [5,8,12,16,24,28,32]
  let as := if sign=0 then [0,1] else [0,1,2,3]
  if xs.length = 8 then
    (as.map fun a => ((as ++ as.map (· + 4)).filter fun b =>
      threeTest n sign a b && xs.contains (classTwo a+8*classTwo b)).length).sum
  else 0

def oldSizes (n : ℕ) := [0,1,2].map (oldCount n)

theorem mixed_old_zeros :
    oldSizes 26 = [1,1,1] ∧ oldSizes 19 = [1,1,2] ∧
    oldSizes 11 = [1,2,1] ∧ oldSizes 10 = [1,2,2] := by decide +kernel

theorem mixed_old_ones :
    oldSizes 7 = [2,1,1] ∧ oldSizes 5 = [2,1,2] ∧
    oldSizes 134 = [2,4,1] ∧ oldSizes 23 = [2,2,2] := by decide +kernel

def Acute (n : ℚ) := Nonempty (Triangle (2*n) n)
def Obtuse (n : ℚ) := Nonempty (Triangle (2*n) (-n))

theorem mixed_positive_first : Obtuse 19 ∧ Acute 11 ∧ Acute 10 ∧ Obtuse 10 := by
  refine ⟨⟨⟨544/105,1995/136,254659/14280,?_,?_,?_,?_,?_⟩⟩,
    ⟨⟨48/5,55/12,499/60,?_,?_,?_,?_,?_⟩⟩,
    ⟨⟨5,8,7,?_,?_,?_,?_,?_⟩⟩,⟨⟨16/3,15/2,67/6,?_,?_,?_,?_,?_⟩⟩⟩ <;> norm_num

theorem mixed_positive_second :
    Congruent 7 ∧ (Congruent 5 ∧ Obtuse 5) ∧ (Congruent 134 ∧ Acute 134) ∧
    (Congruent 23 ∧ Acute 23 ∧ Obtuse 23) := by
  refine ⟨triangle_7,⟨triangle_5,⟨⟨8,5/2,19/2,?_,?_,?_,?_,?_⟩⟩⟩,
    ⟨⟨⟨17065101/121499,485996/254703,4346933487845/30946159797,?_,?_,?_,?_,?_⟩⟩,
      ⟨⟨77/3,1608/77,5461/231,?_,?_,?_,?_,?_⟩⟩⟩,
    ⟨triangle_23,⟨⟨10560/949,21827/2640,25075873/2505360,?_,?_,?_,?_,?_⟩⟩,
      ⟨⟨14/5,230/7,1202/35,?_,?_,?_,?_,?_⟩⟩⟩⟩ <;> norm_num

#print axioms mixed_old_zeros
#print axioms mixed_old_ones
#print axioms mixed_positive_first
#print axioms mixed_positive_second

end CongruentNumbersAndThetaLifting
