import ErdosHajnalBlockadesAndSixVertexSystems.EhbCFlags

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def degCode (n x i : Nat) : Nat :=
  total (fun j => (link x i j).toNat) n

/-- Sum of neighbour weights plus twice the rooted triangle count. -/
def loadAt (n x i : Nat) : Nat :=
  total (fun j =>
    if link x i j then
      7 + degCode n x j + total (fun k => (link x i k && link x j k).toNat) n
    else 0) n

/-- A separating invariant on the six-vertex table. -/
def moment (n x : Nat) : Nat := total (fun i => (loadAt n x i)^3) n

end Ehb
