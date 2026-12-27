import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.PermutationOrbits

/- At most eight letters, numbered from zero, one octal digit for each image. -/
def act (g i : Nat) : Nat := g / 8 ^ i % 8

def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => pack f i + f i * 8 ^ i

def product (n g h : Nat) : Nat := pack (fun i => act g (act h i)) n

def distinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

def permutation (n g : Nat) : Bool :=
  g < 8 ^ n && ((List.range n).all fun i => act g i < n) &&
  distinct ((List.range n).map (act g))

def transitiveGroup (n : Nat) (gs : List Nat) : Bool :=
  0 < n && n ≤ 8 && distinct gs && gs.contains (pack id n) &&
  gs.all (permutation n) &&
  ((List.range n).all fun i => gs.any fun g => act g 0 == i) &&
  gs.all fun g => gs.all fun h => gs.contains (product n g h)

/-- The size of the cycle if i is its least point, and zero otherwise. -/
def firstReturn (g i : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, y, d =>
    if y == i then d else if y < i then 0 else firstReturn g i k (act g y) (d + 1)

def cycleLengths (n g : Nat) : List Nat :=
  ((List.range n).map fun i => firstReturn g i n (act g i) 1).filter fun d => 0 < d

def index (n g : Nat) : Nat := n - (cycleLengths n g).length

def minIndex (n : Nat) (gs : List Nat) : Nat :=
  (gs.filter fun g => g != pack id n).foldl (fun a g => min a (index n g)) n

def minimal (n : Nat) (gs : List Nat) : List Nat :=
  let d := minIndex n gs
  gs.filter fun g => index n g == d

def toPower (g : Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | e + 1 => act g (toPower g i e)

/-- h g h⁻¹ = kᵉ, with admissible exponents depending on h. -/
def linked (n : Nat) (gs : List Nat) (powers : Nat → List Nat) (g k : Nat) : Bool :=
  gs.any fun h => (powers h).any fun e =>
    (List.range n).all fun i => act h (act g i) == toPower k (act h i) e

def leastInOrbit (n : Nat) (gs : List Nat) (powers : Nat → List Nat)
    (elements : List Nat) : List Nat :=
  elements.filter fun g => !(elements.any fun k => k < g && linked n gs powers g k)

def b (n : Nat) (gs : List Nat) (powers : Nat → List Nat) : Nat :=
  (leastInOrbit n gs powers (minimal n gs)).length

def cyclic (n : Nat) : List Nat :=
  (List.range n).map fun u => pack (fun i => (i + u) % n) n

def kleinFour : List Nat := [1672, 1217, 538, 83]
def triangle : List Nat := [136, 80, 129, 17, 66, 10]
def square : List Nat := [1672, 209, 538, 1091, 664, 1217, 1546, 83]
def tetrahedron : List Nat :=
  [1672, 720, 1112, 1217, 1553, 153, 1602, 202, 538, 643, 1035, 83]
def fullFour : List Nat :=
  tetrahedron ++ [1224, 1616, 664, 1665, 209, 1049, 706, 1546, 90, 1091, 139, 531]

def sextic (s a b' : Nat) : Nat :=
  pack (fun i => 3 * ((i / 3 + s) % 2) + (i + (if i < 3 then a else b')) % 3) 6

def wreath : List Nat :=
  (List.range 18).map fun j => sextic (j / 9) (j / 3 % 3) (j % 3)

def axis : List Nat := [sextic 0 0 1, sextic 0 0 2, sextic 0 1 0, sextic 0 2 0]

def fullPowers (_ : Nat) : List Nat := [1, 2]

def twisted (g : Nat) : List Nat := if act g 0 < 3 then [1] else [2]

def splitPowers (_ : Nat) : List Nat := [1]

theorem wreathGroup : transitiveGroup 6 wreath = true ∧ wreath.length = 18 := by
  decide +kernel

theorem cycleTypes :
    (wreath.filter fun g => cycleLengths 6 g == [1, 1, 1, 1, 1, 1]).length = 1 ∧
    (wreath.filter fun g => cycleLengths 6 g == [1, 1, 1, 3]).length = 2 ∧
    (wreath.filter fun g => cycleLengths 6 g == [3, 1, 1, 1]).length = 2 ∧
    (wreath.filter fun g => cycleLengths 6 g == [3, 3]).length = 4 ∧
    (wreath.filter fun g => cycleLengths 6 g == [2, 2, 2]).length = 3 ∧
    (wreath.filter fun g => cycleLengths 6 g == [6]).length = 6 := by
  decide +kernel

theorem wreathIndex : minIndex 6 wreath = 2 ∧ minimal 6 wreath = axis := by
  decide +kernel

theorem rationalConjugacy :
    b 6 wreath splitPowers = 2 ∧ b 6 wreath fullPowers = 1 := by
  decide +kernel

theorem cyclotomicFibre : b 6 wreath twisted = 2 ∧
    max (b 6 wreath fullPowers) (b 6 wreath twisted) = 2 := by
  decide +kernel

theorem twistedPairs :
    linked 6 wreath twisted (sextic 0 1 0) (sextic 0 0 2) = true ∧
    linked 6 wreath twisted (sextic 0 2 0) (sextic 0 0 1) = true ∧
    linked 6 wreath twisted (sextic 0 1 0) (sextic 0 2 0) = false := by
  decide +kernel

/-- Independent generators in the two order-three blocks. -/
def baseGroup : List Nat := wreath.filter fun g => act g 0 < 3

def spanAxis (g : Nat) : List Nat :=
  let t := sextic 1 0 0
  let k := product 6 t (product 6 g t)
  [pack id 6, g, product 6 g g].flatMap fun a =>
    [pack id 6, k, product 6 k k].map (product 6 a)

/-- Every normal subgroup meeting the minimum contains the full base.
The certificate lists words in each generator and its block conjugate. -/
theorem axisGeneration :
    baseGroup.length = 9 ∧
    (axis.all fun g => baseGroup.all fun k => (spanAxis g).contains k) = true := by
  decide +kernel

theorem baseQuotient :
    (wreath.all fun g => wreath.all fun h =>
      (act (product 6 g h) 0 < 3 : Bool) ==
        ((act g 0 < 3 : Bool) == (act h 0 < 3 : Bool))) = true ∧
    wreath.contains (sextic 1 0 0) = true ∧
    product 6 (sextic 1 0 0) (sextic 1 0 0) = pack id 6 := by
  decide +kernel

def profile (n : Nat) (gs : List Nat) (es : List Nat) : Nat × Nat :=
  (minIndex n gs, b n gs fun _ => es)

theorem regularActions :
    profile 2 (cyclic 2) [1] = (1, 1) ∧ profile 3 (cyclic 3) [1, 2] = (2, 1) ∧
    profile 5 (cyclic 5) [1, 2, 3, 4] = (4, 1) ∧
    profile 4 (cyclic 4) [1] = (2, 1) ∧ profile 4 kleinFour [1] = (2, 3) ∧
    profile 3 (cyclic 3) [1] = (2, 2) := by
  decide +kernel

theorem smallActions :
    profile 3 triangle [1] = (1, 1) ∧ profile 4 square [1] = (1, 1) ∧
    profile 4 tetrahedron [1, 5] = (2, 2) ∧ profile 4 fullFour [1] = (1, 1) := by
  decide +kernel

theorem checkedActions :
    transitiveGroup 2 (cyclic 2) = true ∧ transitiveGroup 3 (cyclic 3) = true ∧
    transitiveGroup 4 (cyclic 4) = true ∧ transitiveGroup 5 (cyclic 5) = true ∧
    transitiveGroup 4 kleinFour = true ∧ transitiveGroup 3 triangle = true ∧
    transitiveGroup 4 square = true ∧ transitiveGroup 4 tetrahedron = true ∧
    transitiveGroup 4 fullFour = true := by
  decide +kernel

end EffectiveDiscriminantsAndMalle.PermutationOrbits

#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.wreathGroup
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.cycleTypes
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.wreathIndex
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.rationalConjugacy
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.cyclotomicFibre
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.twistedPairs
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.axisGeneration
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.baseQuotient
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.regularActions
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.smallActions
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.checkedActions
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.act
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.pack
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.product
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.distinct
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.permutation
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.transitiveGroup
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.firstReturn
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.cycleLengths
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.index
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.minIndex
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.minimal
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.toPower
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.linked
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.leastInOrbit
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.b
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.cyclic
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.kleinFour
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.triangle
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.square
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.tetrahedron
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.fullFour
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.sextic
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.wreath
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.axis
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.fullPowers
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.twisted
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.splitPowers
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.baseGroup
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.spanAxis
#print axioms EffectiveDiscriminantsAndMalle.PermutationOrbits.profile
