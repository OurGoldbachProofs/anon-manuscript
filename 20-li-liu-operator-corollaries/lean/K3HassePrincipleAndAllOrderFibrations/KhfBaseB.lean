import K3HassePrincipleAndAllOrderFibrations.KhfSextic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic

open MvPolynomial
variable {R : Type*} [CommRing R]

def coBxx (x y z : R) : R :=
    (52)*x^2 +
    (16)*x*y +
    (-3)*x*z +
    (-1)*y*z

def coBxy (x y z : R) : R :=
    (50)*x^2 +
    (16)*x*y +
    (-3)*x*z +
    (-1)*y*z

def coBxz (x _y z : R) : R :=
    (28)*x^2 +
    (-2)*x*z

def coBxt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certBx (x y z : R) :
    (470 : R) * x^4 =
      coBxx x y z * qa x y z +
      coBxy x y z * qc x y z +
      coBxz x y z * qd x y z +
      coBxt x y z * qf x y z := by
  unfold coBxx coBxy coBxz coBxt qa qc qd qf
  ring

def coByx (x y z : R) : R :=
    (152)*x^2 +
    (-134)*x*y +
    (172)*x*z +
    (-235)*y^2 +
    (-21)*y*z

def coByy (x y z : R) : R :=
    (-360)*x^2 +
    (-134)*x*y +
    (172)*x*z +
    (-235)*y^2 +
    (-21)*y*z

def coByz (x y z : R) : R :=
    (-352)*x^2 +
    (-512)*x*z +
    (470)*y^2

def coByt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certBy (x y z : R) :
    (470 : R) * y^4 =
      coByx x y z * qa x y z +
      coByy x y z * qc x y z +
      coByz x y z * qd x y z +
      coByt x y z * qf x y z := by
  unfold coByx coByy coByz coByt qa qc qd qf
  ring

def coBzx (x y z : R) : R :=
    (-3158)*x^2 +
    (836)*x*y +
    (-803)*x*z +
    (-1880)*y^2 +
    (-581)*y*z +
    (470)*z^2

def coBzy (x y z : R) : R :=
    (-2910)*x^2 +
    (836)*x*y +
    (-803)*x*z +
    (-940)*y^2 +
    (-581)*y*z

def coBzz (x y z : R) : R :=
    (12508)*x^2 +
    (-3042)*x*z +
    (1880)*y^2

def coBzt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certBz (x y z : R) :
    (470 : R) * z^4 =
      coBzx x y z * qa x y z +
      coBzy x y z * qc x y z +
      coBzz x y z * qd x y z +
      coBzt x y z * qf x y z := by
  unfold coBzx coBzy coBzz coBzt qa qc qd qf
  ring


end Sextic
end K3HassePrincipleAndAllOrderFibrations
end
