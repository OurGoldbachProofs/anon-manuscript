import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV6.RootFactors

abbrev Pair := Int × Int

def ringData (d : Nat) : Pair :=
  if d = 17 then (4,1) else if d = 5 then (1,1) else (Int.ofNat d,0)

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

theorem roots17_0 :
    factor 17 (-1120, -64) (1, 0) [(2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (-35, -2)] = true ∧
    factor 17 (121, 80) (-3, -2) [(-35, -2)] = true ∧
    factor 17 (-1241, -144) (-1, 0) [(-35, -2), (-35, -2)] = true := by decide +kernel

theorem roots17_1 :
    factor 17 (82400, 52736) (3, 2) [(2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (-13, -6), (-9, -8)] = true ∧
    factor 17 (73027, 46762) (-3, -2) [(-13, -6), (-13, -6), (-9, -8)] = true ∧
    factor 17 (9373, 5974) (-1, 0) [(-13, -6), (-9, -8), (-9, -8)] = true := by decide +kernel

theorem roots17_2 :
    factor 17 (9248, -6656) (-1, 0) [(2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (-33, 8), (1, -8)] = true ∧
    factor 17 (-6945, 856) (1, 0) [(-33, 8), (1, -8), (1, -8)] = true ∧
    factor 17 (16193, -7512) (1, 0) [(-33, 8), (-33, 8), (1, -8)] = true := by decide +kernel

theorem roots3_0 :
    factor 3 (4322798992, -2495769160) (3650401, -2107560) [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (-2, -3), (-2, -3), (-2, -17), (-2, -17)] = true ∧
    factor 3 (1145, 671) (2, 1) [(1, 1), (-2, -3), (-2, -17)] = true ∧
    factor 3 (4322797847, -2495769831) (-2, -1) [(1, 1), (-2, -3), (-2, -17), (251236541, -145051484)] = true := by decide +kernel

theorem roots3_1 :
    factor 3 (-1416, -944) (7, -4) [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (-4, -5), (-4, 5), (0, 1)] = true ∧
    factor 3 (-1593, -1121) (-1, 0) [(1, 1), (-4, -5), (-4, -5), (-4, 5), (0, 1)] = true ∧
    factor 3 (177, 177) (-1, 0) [(1, 1), (-4, -5), (-4, 5), (0, 1), (0, 1)] = true := by decide +kernel

theorem roots3_2 :
    factor 3 (2238400, 1292344) (1, 0) [(1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (-1, -2), (77, 46), (-5, -6)] = true ∧
    factor 3 (-65617, -37921) (1, 0) [(1, 1), (-1, -2), (-1, -2), (77, 46), (-5, -6)] = true ∧
    factor 3 (2304017, 1330265) (1, 0) [(1, 1), (-1, -2), (77, 46), (77, 46), (-5, -6)] = true := by decide +kernel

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

end NumberFieldTwoTorsionV6.RootFactors
