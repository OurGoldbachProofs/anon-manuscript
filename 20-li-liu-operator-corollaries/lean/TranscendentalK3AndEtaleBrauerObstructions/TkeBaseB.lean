import TranscendentalK3AndEtaleBrauerObstructions.TkeSextic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Sextic

open MvPolynomial
variable {R : Type*} [CommRing R]

def coBxx (x y z : R) : R :=
    (-2)*x^2 +
    (20)*x*y +
    (2)*x*z

def coBxy (x y _z : R) : R :=
    (-3)*x^2 +
    (10)*x*y

def coBxz (x _y z : R) : R :=
    (-9)*x^2 +
    (-10)*x*z

def coBxt (x _y _z : R) : R :=
    (-1)*x^2

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certBx (x y z : R) :
    (1 : R) * x^4 =
      coBxx x y z * qa x y z +
      coBxy x y z * qc x y z +
      coBxz x y z * qd x y z +
      coBxt x y z * qf x y z := by
  unfold coBxx coBxy coBxz coBxt qa qc qd qf
  ring

def coByx (x y _z : R) : R :=
    x*y +
    (-5)*y^2

def coByy (x y _z : R) : R :=
    x*y

def coByz (x y z : R) : R :=
    (4)*x*y +
    (-1)*x*z

def coByt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certBy (x y z : R) :
    (25 : R) * y^4 =
      coByx x y z * qa x y z +
      coByy x y z * qc x y z +
      coByz x y z * qd x y z +
      coByt x y z * qf x y z := by
  unfold coByx coByy coByz coByt qa qc qd qf
  ring

def coBzx (x y z : R) : R :=
    (-9)*x^2 +
    (-110)*x*y +
    (-10)*y*z +
    (9)*z^2

def coBzy (x y z : R) : R :=
    (-9)*x^2 +
    (-55)*x*y +
    (-9)*x*z +
    (-5)*y*z +
    (5)*z^2

def coBzz (x y z : R) : R :=
    (59)*x^2 +
    (155)*x*y +
    (65)*x*z

def coBzt (x _y _z : R) : R :=
    (-5)*x^2

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certBz (x y z : R) :
    (5 : R) * z^4 =
      coBzx x y z * qa x y z +
      coBzy x y z * qc x y z +
      coBzz x y z * qd x y z +
      coBzt x y z * qf x y z := by
  unfold coBzx coBzy coBzz coBzt qa qc qd qf
  ring


end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
end
