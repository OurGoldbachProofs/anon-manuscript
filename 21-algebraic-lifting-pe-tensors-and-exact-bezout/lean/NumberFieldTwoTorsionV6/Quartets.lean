import NumberFieldTwoTorsionV6.RealTriple
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace NumberFieldTwoTorsionV6.Quartets

def value2_0 : Nat := RealTriple.matrixMenu 6
    [[1, 7], [9, 7], [1, 56], [9, 56]]
    [[0, 1, 7, 0], [1, 3, 4, 32], [0, 2, 5, 9], [1, 3, 4, 40], [0, 1, 3, 56], [1, 3, 4, 24], [0, 3, 5, 49], [1, 3, 4, 16]]
    [[]]

theorem mask2_0 : value2_0 = 0xaaeefa00 := by decide +kernel

def value2_1 : Nat := RealTriple.matrixMenu 6
    [[8, 63], [1, 63], [8, 7], [1, 7]]
    [[0, 3, 5, 49], [1, 3, 4, 16], [0, 1, 3, 60], [1, 3, 4, 24], [0, 2, 5, 8], [1, 3, 4, 40], [0, 1, 7, 0], [1, 3, 4, 32]]
    [[]]

theorem mask2_1 : value2_1 = 0xafbbaa := by decide +kernel

def value2_2 : Nat := RealTriple.matrixMenu 6
    [[1, 56], [9, 56], [1, 7], [9, 7]]
    [[0, 1, 3, 56], [1, 3, 4, 24], [0, 3, 5, 49], [1, 3, 4, 16], [0, 1, 7, 0], [1, 3, 4, 32], [0, 2, 5, 9], [1, 3, 4, 40]]
    [[]]

theorem mask2_2 : value2_2 = 0xaf00aaee := by decide +kernel

def value2_3 : Nat := RealTriple.matrixMenu 6
    [[8, 7], [1, 7], [8, 63], [1, 63]]
    [[0, 2, 5, 8], [1, 3, 4, 40], [0, 1, 7, 0], [1, 3, 4, 32], [0, 3, 5, 49], [1, 3, 4, 16], [0, 1, 3, 60], [1, 3, 4, 24]]
    [[]]

theorem mask2_3 : value2_3 = 0xbbaa00fa := by decide +kernel

theorem obstruction2 :
    value2_0 &&& value2_1 &&& value2_2 &&& value2_3 = 0 ∧
    value2_0 &&& value2_1 &&& value2_2 ≠ 0 ∧ value2_0 &&& value2_1 &&& value2_3 ≠ 0 ∧
    value2_0 &&& value2_2 &&& value2_3 ≠ 0 ∧ value2_1 &&& value2_2 &&& value2_3 ≠ 0 := by
  rw [mask2_0,mask2_1,mask2_2,mask2_3]
  decide +kernel

def value5_0 : Nat := RealTriple.matrixMenu 8
    [[144, 48], [153, 48], [144, 3], [153, 3]]
    [[0, 2, 5, 33], [1, 2, 4, 96], [0, 1, 2, 0], [1, 2, 4, 64], [0, 3, 5, 17], [1, 2, 4, 80], [0, 1, 6, 48], [1, 2, 4, 112]]
    [[17, 129], [1, 152]]

theorem mask5_0 : value5_0 = 0xeb00aabb := by decide +kernel

def value5_1 : Nat := RealTriple.matrixMenu 8
    [[144, 3], [153, 3], [144, 48], [153, 48]]
    [[0, 3, 5, 17], [1, 2, 4, 80], [0, 1, 6, 48], [1, 2, 4, 112], [0, 2, 5, 33], [1, 2, 4, 96], [0, 1, 2, 0], [1, 2, 4, 64]]
    [[17, 129], [1, 152]]

theorem mask5_1 : value5_1 = 0xaabbbe00 := by decide +kernel

def value5_2 : Nat := RealTriple.matrixMenu 8
    [[144, 176], [153, 176], [144, 187], [153, 187]]
    [[12, 17, 34, 192], [8, 128, 17, 34], [14, 153, 34, 194], [10, 136, 40, 85], [135, 17, 45, 75], [136, 17, 41, 79], [133, 28, 47, 73], [136, 24, 43, 77]]
    [[14, 224], [6, 96]]

theorem mask5_2 : value5_2 = 0x7fdf5f := by decide +kernel

def value5_3 : Nat := RealTriple.matrixMenu 8
    [[153, 3], [144, 3], [153, 48], [144, 48]]
    [[0, 1, 2, 0], [1, 2, 4, 64], [0, 2, 5, 33], [1, 2, 4, 96], [0, 1, 6, 48], [1, 2, 4, 112], [0, 3, 5, 17], [1, 2, 4, 80]]
    [[1, 152], [17, 129]]

theorem mask5_3 : value5_3 = 0xeeaa00be := by decide +kernel

theorem obstruction5 :
    value5_0 &&& value5_1 &&& value5_2 &&& value5_3 = 0 ∧
    value5_0 &&& value5_1 &&& value5_2 ≠ 0 ∧ value5_0 &&& value5_1 &&& value5_3 ≠ 0 ∧
    value5_0 &&& value5_2 &&& value5_3 ≠ 0 ∧ value5_1 &&& value5_2 &&& value5_3 ≠ 0 := by
  rw [mask5_0,mask5_1,mask5_2,mask5_3]
  decide +kernel

end NumberFieldTwoTorsionV6.Quartets
