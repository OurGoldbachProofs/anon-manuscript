import NumberFieldTwoTorsionV6.SplitReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace NumberFieldTwoTorsionV6.RealTriple

open SplitReal (Elem four join count kernel small Table)

def mul (a b : Elem) : Elem := (a.1*b.1+3*a.2*b.2,a.1*b.2+a.2*b.1)
def norm (a : Elem) : Int := a.1*a.1-3*a.2*a.2
def disc (h c : Elem) : Elem :=
  let x := mul h (mul c (h.1-c.1,h.2-c.2))
  mul (16,0) (mul x x)

/-- Two real signs and eight dyadic unit classes. The local system
has two copies of six variables and eight choices of odd units. -/
def matrixMenu (n : Nat) (real dyadic odd : Table) : Nat :=
  let k := fun t : Table => fun i : Nat => kernel n (t[i]?.getD [])
  join (fun i =>
    let q := fun j : Nat =>
      let fixed := k real i &&& k dyadic j
      odd.any (fun rows => small (fixed &&& kernel n rows))
    four q + (four (fun j => q (4+j)) <<< 4)) 8

def first : Nat := matrixMenu 12
    [[25, 325], [1625, 325], [25, 320], [1625, 320]]
    [[21, 0, 1105, 986], [715, 0, 1675, 277], [708, 15, 1685, 267], [11, 715, 1681, 271], [730, 0, 1690, 277], [21, 715, 0, 1690], [11, 704, 1690, 964], [715, 15, 1690, 267]]
    [[25, 1105, 21, 325, 0, 32], [25, 1105, 21, 325, 32, 2048], [25, 1105, 320, 1045, 0, 32], [25, 1105, 320, 1045, 32, 2048], [1088, 537, 21, 325, 0, 32], [1088, 537, 21, 325, 32, 2048], [1088, 537, 320, 1045, 0, 32], [1088, 537, 320, 1045, 32, 2048]]

theorem first_data :
    disc (4322798992, -2495769160) (1145, 671) = (13232277869353983195654679257113108730056704, -7639659189863449861406448088345865562882048) ∧
    norm (-2, -3) = -23 ∧ norm (-2, -17) = -863 ∧ norm (251236541, -145051484) = 501837913 := by decide +kernel

theorem first_mask : first = 0xdecc00ed := by decide +kernel

def second : Nat := matrixMenu 12
    [[585, 53], [9, 53], [585, 3445], [9, 3445]]
    [[53, 3315, 3640, 130], [3266, 3640, 130, 309], [55, 3315, 130, 3851], [3264, 3595, 130, 311], [9, 3315, 3640, 399], [3326, 3640, 143, 265], [11, 3315, 3761, 3895], [3324, 3639, 141, 267]]
    [[43, 2240, 211, 1027, 27, 3776], [43, 2240, 211, 1027, 59, 1755], [43, 2240, 208, 1043, 27, 3776], [43, 2240, 208, 1043, 59, 1755], [2275, 547, 211, 1027, 27, 3776], [2275, 547, 211, 1027, 59, 1755], [2275, 547, 208, 1043, 27, 3776], [2275, 547, 208, 1043, 59, 1755]]

theorem second_data :
    disc (-1416, -944) (-1593, -1121) = (217572316274060439552, 125614530833985110016) ∧
    norm (-4, -5) = -59 ∧ norm (-4, 5) = -59 ∧ norm (0, 1) = -3 := by decide +kernel

theorem second_mask : second = 0xa5b7ff96 := by decide +kernel

def third : Nat := matrixMenu 12
    [[2665, 1344], [2624, 1344], [2665, 1365], [2624, 1365]]
    [[45, 1235, 3640, 3770], [1274, 3640, 3770, 301], [1235, 3631, 3770, 275], [19, 2808, 3770, 1476], [17, 1235, 3640, 4015], [1222, 3640, 3759, 273], [1235, 3603, 3729, 303], [47, 2795, 2665, 1528]]
    [[31, 1472, 31, 975, 47, 975], [31, 1472, 31, 975, 15, 3040], [31, 1472, 15, 1984, 47, 975], [31, 1472, 15, 1984, 15, 3040], [1495, 535, 31, 975, 47, 975], [1495, 535, 31, 975, 15, 3040], [1495, 535, 15, 1984, 47, 975], [1495, 535, 15, 1984, 15, 3040]]

theorem third_data :
    disc (2238400, 1292344) (-65617, -37921) = (58693197614527251829625141001300004864, 33886533442347209620806094936979816448) ∧
    norm (-1, -2) = -11 ∧ norm (77, 46) = -419 ∧ norm (-5, -6) = -83 := by decide +kernel

theorem third_mask : third = 0x697bff5a := by decide +kernel

theorem verify : count 32 first = 16 ∧ count 32 second = 22 ∧ count 32 third = 22 ∧
    first &&& second ≠ 0 ∧ second &&& third ≠ 0 ∧ first &&& third ≠ 0 ∧
    first &&& second &&& third = 0 := by
  rw [first_mask, second_mask, third_mask]
  decide +kernel

theorem threshold {E : Type} (good : E → Nat) (sep : E → E → Prop)
    (pair : ∀ x y, sep x y → good x &&& good y ≠ 0)
    (a b c : E) (ab : sep a b) (ac : sep a c) (bc : sep b c)
    (ha : good a = first) (hb : good b = second) (hc : good c = third) :
    (∀ x y, sep x y → good x &&& good y ≠ 0) ∧
    ∃ x y z, sep x y ∧ sep x z ∧ sep y z ∧ good x &&& good y &&& good z = 0 := by
  refine ⟨pair, a,b,c,ab,ac,bc,?_⟩
  rw [ha,hb,hc]
  exact verify.2.2.2.2.2.2

end NumberFieldTwoTorsionV6.RealTriple
