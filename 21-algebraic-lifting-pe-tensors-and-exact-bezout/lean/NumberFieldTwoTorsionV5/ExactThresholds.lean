import NumberFieldTwoTorsionV5.Reduction
import NumberFieldTwoTorsionV5.Geometry
import NumberFieldTwoTorsionV5.RealSigns
import NumberFieldTwoTorsionV5.Sextic
import NumberFieldTwoTorsionV5.SharedPrime
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV5.ExactThresholds

def witness : List (List Nat) :=
  [[4,2,4,2,4,2,4,2,4,2,2,2,4,2,2,2],
   [2,2,4,2,2,2,4,2,2,2,2,2,2,2,2,2],
   [2,0,2,0,2,0,2,0,2,0,2,0,4,2,2,2],
   [2,2,4,2,2,2,4,2,2,2,4,2,4,4,4,4]]

def goodLabels (M : List (List Nat)) : List Nat :=
  (List.range 16).filter fun j => M.any fun row => row[j]?.any fun n => n ≤ 1

theorem witness_cells : goodLabels witness = [1,3,5,7,9,11] := by decide +kernel

/-- Six possible conflict types left by the support tests. The second
entry encodes all available intersection dimensions as a bitset. -/
def conflicts : List (Nat × Nat) := [(1,4),(1,8),(1,12),(2,2),(2,8),(2,10)]

theorem separated : ∀ e ∈ conflicts, e.2.testBit e.1 = false := by decide +kernel

theorem row_histogram :
    396+576+2610+108+468+858 = 5016 ∧
    3744+480+480+192+108+12 = 5016 := by decide +kernel

theorem split_bound_of_spectra {I X : Type}
    (row : I → X → Prop) (d : X → X → Nat) (t spec : I → I → Nat)
    (f : I → X) (valid : ∀ i, row i (f i))
    (metric : ∀ i j, d (f i) (f j) = t i j)
    (spectrum : ∀ i j x y, row i x → row j y → (spec i j).testBit (d x y) = true)
    (bad : Nat) (table : 11 ≤ bad → ∃ i j, (t i j, spec i j) ∈ conflicts) :
    bad ≤ 10 := by
  by_contra! h
  obtain ⟨i,j,m⟩ := table h
  have v := spectrum i j (f i) (f j) (valid i) (valid j)
  rw [metric] at v
  have w : (spec i j).testBit (t i j) = false := separated _ m
  rw [w] at v
  cases v

theorem split_threshold {E : Type} (good bad : E → Nat)
    (cover : ∀ e, 16 ≤ good e + bad e) (bound : ∀ e, bad e ≤ 10)
    (w : E) (exampleCount : good w = (goodLabels witness).length) :
    good w = 6 ∧ ∀ e, 6 ≤ good e := by
  rw [witness_cells] at exampleCount
  exact ⟨exampleCount, fun e => Geometry.sixteen_cells _ _ (cover e) (bound e)⟩

theorem split_obstruction :
    (0x174d : Nat) &&& 0xe8b2 = 0 ∧ (0x174d : Nat) ||| 0xe8b2 = 65535 := by
  decide +kernel

theorem four_real :
    (0xaaeefa00 : Nat) &&& 0x00afbbaa &&& 0xaf00aaee &&& 0xbbaa00fa = 0 ∧
    (0x00deedcc : Nat) &&& 0xccedde00 &&& 0xffcc00ff &&& 0xed00ccde = 0 ∧
    (0xeb00aabb : Nat) &&& 0xaabbbe00 &&& 0x007fdf5f &&& 0xeeaa00be = 0 := by
  decide +kernel

/-- Integral coordinates in the basis satisfying w² = w - 2. -/
def mul (x y : Int × Int) : Int × Int :=
  (x.1*y.1 - 2*x.2*y.2, x.1*y.2 + x.2*y.1 + x.2*y.2)

def norm (x : Int × Int) : Int := x.1^2 + x.1*x.2 + 2*x.2^2

def discr (h c : Int × Int) : Int × Int :=
  let t := mul (mul h c) (h.1-c.1,h.2-c.2)
  mul (16,0) (mul t t)

theorem norm_witness :
    norm (-1,-2) = 11 ∧ norm (17,2) = 331 ∧
    mul (1,-1) (mul (-1,-2) (17,2)) = (-89,9) ∧
    mul (16,0) (-89,9) = (-1424,144) ∧
    mul (-1,-2) (-89,9) = (125,151) ∧
    mul (17,2) (-89,9) = (-1549,-7) ∧
    discr (-1424,144) (125,151) = (-550980035311013888,4193496838455930880) := by
  decide +kernel

end NumberFieldTwoTorsionV5.ExactThresholds
