import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

set_option maxHeartbeats 20000000
set_option maxRecDepth 4096
namespace NormalMap

def mat : List (List Nat) := [
  [0, 2, 1, 2, 1, 2, 1, 2, 1, 0, 0, 2],
  [2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0],
  [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0],
  [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2],
  [1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2],
  [2, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1]]

def inverseRows : List (List Nat) := [
  [2, 2, 2, 1, 2, 0, 0, 2, 0, 1, 1, 1],
  [2, 2, 2, 1, 2, 1, 0, 2, 0, 1, 1, 1],
  [2, 2, 2, 1, 2, 0, 2, 2, 0, 1, 1, 1],
  [1, 1, 1, 2, 1, 0, 0, 2, 0, 0, 0, 0],
  [2, 2, 2, 1, 2, 0, 0, 2, 2, 1, 1, 1],
  [0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [2, 2, 2, 2, 2, 0, 0, 2, 0, 1, 1, 1],
  [0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0],
  [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 2, 0],
  [1, 1, 1, 0, 1, 0, 0, 1, 0, 2, 0, 0],
  [1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0]]

def test (a b : List (List Nat)) : Bool :=
  a.length == 12 && b.length == 12 &&
  (a ++ b).all (fun row => row.length == 12) &&
  a.zipIdx.all fun (r,i) => b.zipIdx.all fun (s,j) =>
    (List.zipWith Nat.mul r s).sum % 3 == (if i = j then 1 else 0)

theorem inverse : test mat inverseRows = true := by decide +kernel

theorem liesOn :
    (((-1:Int)^2-(-1)^2)*(0^2-1)-2*(-1)*0) -
    (((-1)^2-(-1)^2)*(0^2-1)-2*(-1)*0) +
    ((0^2-(-1)^2)*((-1)^2-1)-2*0*(-1)) -
    (((-1)^2-(-1-(-1)+(-1))^2)*(0^2-1)-2*(-1)*0) = 0 := by decide +kernel

end NormalMap
