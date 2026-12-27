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

def coCxx (x y z : R) : R :=
    (223)*x^2 +
    (-62)*x*y +
    (-16)*x*z +
    y*z

def coCxy (x y z : R) : R :=
    (223)*x^2 +
    (-158)*x*y +
    (-16)*x*z +
    (-2)*y^2 +
    y*z

def coCxz (x y z : R) : R :=
    (200)*x^2 +
    (-124)*x*y +
    (96)*x*z +
    (2)*y*z

def coCxt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certCx (x y z : R) :
    (1538 : R) * x^4 =
      coCxx x y z * qa x y z +
      coCxy x y z * qb x y z +
      coCxz x y z * qe x y z +
      coCxt x y z * qf x y z := by
  unfold coCxx coCxy coCxz coCxt qa qb qe qf
  ring

def coCyx (x y z : R) : R :=
    (-300)*x^2 +
    (-558)*x*y +
    (-144)*x*z +
    (769)*y^2 +
    (9)*y*z

def coCyy (x y z : R) : R :=
    (-300)*x^2 +
    (-1422)*x*y +
    (-144)*x*z +
    (751)*y^2 +
    (9)*y*z

def coCyz (x y z : R) : R :=
    (1800)*x^2 +
    (-1116)*x*y +
    (864)*x*z +
    (18)*y*z

def coCyt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certCy (x y z : R) :
    (1538 : R) * y^4 =
      coCyx x y z * qa x y z +
      coCyy x y z * qb x y z +
      coCyz x y z * qe x y z +
      coCyt x y z * qf x y z := by
  unfold coCyx coCyy coCyz coCyt qa qb qe qf
  ring

def coCzx (x y z : R) : R :=
    (1761)*x^2 +
    (-62)*x*y +
    (-16)*x*z +
    y*z +
    (1538)*z^2

def coCzy (x y z : R) : R :=
    (12527)*x^2 +
    (-158)*x*y +
    (-16)*x*z +
    (3074)*y^2 +
    y*z

def coCzz (x y z : R) : R :=
    (200)*x^2 +
    (-124)*x*y +
    (96)*x*z +
    (2)*y*z

def coCzt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certCz (x y z : R) :
    (1538 : R) * z^4 =
      coCzx x y z * qa x y z +
      coCzy x y z * qb x y z +
      coCzz x y z * qe x y z +
      coCzt x y z * qf x y z := by
  unfold coCzx coCzy coCzz coCzt qa qb qe qf
  ring


end Sextic
end K3HassePrincipleAndAllOrderFibrations
end
