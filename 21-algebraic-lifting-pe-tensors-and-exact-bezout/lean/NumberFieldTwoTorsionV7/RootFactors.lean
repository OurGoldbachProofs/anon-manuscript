import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV7.RootFactors

abbrev Pair := Int × Int

def ringData (d : Nat) : Pair :=
  if d = 5 then (1,1) else (Int.ofNat d,0)

def times (d : Nat) (x y : Pair) : Pair :=
  let t := ringData d
  (x.1*y.1+t.1*x.2*y.2, x.1*y.2+x.2*y.1+t.2*x.2*y.2)

def conjugate (d : Nat) (x : Pair) : Pair :=
  (x.1 + (ringData d).2*x.2,-x.2)

/-- Check the unit and multiply the entire prime-power list, including dyadic factors.
    The three equalities in each certificate are ordered H, C, H minus C. -/
def factor (d : Nat) (x u : Pair) (fs : List Pair) : Bool :=
  let n := times d u (conjugate d u)
  n.1.natAbs == 1 && n.2 == 0 && fs.foldl (times d) u == x

theorem roots2_0 :
    factor 2 (2, -1) (-1, 1) [(0, 1)] = true ∧
    factor 2 (10, 7) (7, 5) [(0, 1)] = true ∧
    factor 2 (-8, -8) (-1, -1) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)] = true := by decide +kernel

theorem roots2_1 :
    factor 2 (-10, -7) (-7, -5) [(0, 1)] = true ∧
    factor 2 (-2, 1) (1, -1) [(0, 1)] = true ∧
    factor 2 (-8, -8) (-1, -1) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)] = true := by decide +kernel

theorem roots2_2 :
    factor 2 (-24, 17) (17, -12) [(0, 1)] = true ∧
    factor 2 (0, 1) (1, 0) [(0, 1)] = true ∧
    factor 2 (-24, 16) (-3, 2) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)] = true := by decide +kernel

theorem roots2_3 :
    factor 2 (-24, -17) (-17, -12) [(0, 1)] = true ∧
    factor 2 (0, -1) (-1, 0) [(0, 1)] = true ∧
    factor 2 (-24, -16) (-3, -2) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)] = true := by decide +kernel

theorem roots5_0 :
    factor 5 (-130, -96) (-1, 0) [(2, 0), (1, -8), (1, -8)] = true ∧
    factor 5 (-2, 16) (-1, 0) [(2, 0), (1, -8)] = true ∧
    factor 5 (-128, -112) (0, 1) [(2, 0), (2, 0), (2, 0), (2, 0), (1, -8)] = true := by decide +kernel

theorem roots5_1 :
    factor 5 (-78, -146) (-1, -2) [(2, 0), (2, -5), (2, -5)] = true ∧
    factor 5 (10, 6) (0, -1) [(2, 0), (2, -5)] = true ∧
    factor 5 (-88, -152) (2, 3) [(2, 0), (2, 0), (2, 0), (2, -5)] = true := by decide +kernel

theorem roots5_2 :
    factor 5 (-16, -8) (1, 0) [(2, 0), (2, 0), (2, 0), (-2, -1)] = true ∧
    factor 5 (4, 2) (-1, 0) [(2, 0), (-2, -1)] = true ∧
    factor 5 (-20, -10) (2, -1) [(2, 0), (-2, -1), (-2, -1), (-2, -1)] = true := by decide +kernel

theorem roots5_3 :
    factor 5 (514, 448) (1, 0) [(2, 0), (1, -16), (1, -16)] = true ∧
    factor 5 (2, -32) (1, 0) [(2, 0), (1, -16)] = true ∧
    factor 5 (512, 480) (0, -1) [(2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (1, -16)] = true := by decide +kernel

theorem roots6_0 :
    factor 6 (4, -2) (-49, 20) [(2, 1), (2, 1), (2, 1)] = true ∧
    factor 6 (-1, 0) (-1, 0) [] = true ∧
    factor 6 (5, -2) (5, -2) [] = true := by decide +kernel

theorem roots6_1 :
    factor 6 (-59432, -34694) (5, -2) [(2, 1), (2, 1), (2, 1), (-29, -5), (-7, 1), (-7, 1), (-5, -1), (-5, 1)] = true ∧
    factor 6 (39311, -14953) (-5, 2) [(-29, -5), (-7, 1), (-5, -1), (-5, -1), (-5, 1)] = true ∧
    factor 6 (-98743, -19741) (1, 0) [(-29, -5), (-29, -5), (-7, 1), (-5, -1), (-5, 1)] = true := by decide +kernel

theorem roots6_2 :
    factor 6 (27336, -11658) (5, -2) [(2, 1), (2, 1), (2, 1), (-19, 5), (-11, -3), (-11, 3), (-3, 1), (-3, 1)] = true ∧
    factor 6 (206427, -84085) (-5, 2) [(-19, 5), (-11, -3), (-11, -3), (-11, 3), (-3, 1)] = true ∧
    factor 6 (-179091, 72427) (1, 0) [(-19, 5), (-19, 5), (-11, -3), (-11, 3), (-3, 1)] = true := by decide +kernel

def trial (p : Nat) : Bool :=
  (List.range 37).all fun k => p ≤ (2+k) || p % (2+k) != 0

theorem prime_tests :
    ∀ p ∈ [3, 5, 19, 31, 43, 67, 71, 211, 271, 691], 2 < p ∧ p < 39^2 ∧ trial p = true := by decide +kernel

theorem separated :
    ((-5 : Int)+5) % 19 = 0 ∧ ((-5 : Int)-5) % 19 ≠ 0 ∧
    ((-11 : Int)+3*26) % 67 = 0 ∧ ((-11 : Int)-3*26) % 67 ≠ 0 := by decide +kernel

end NumberFieldTwoTorsionV7.RootFactors
