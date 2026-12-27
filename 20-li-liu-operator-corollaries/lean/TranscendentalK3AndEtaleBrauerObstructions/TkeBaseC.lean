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

def coCxx (x y z : R) : R :=
    (35)*x^2 +
    (60)*x*y +
    (33)*x*z +
    (75)*y*z +
    (-25)*z^2

def coCxy (x y z : R) : R :=
    (-5)*x^2 +
    (-100)*x*y +
    (-35)*x*z +
    (-125)*y*z

def coCxz (x y z : R) : R :=
    (33)*x^2 +
    (40)*x*y +
    (-25)*x*z

def coCxt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certCx (x y z : R) :
    (30 : R) * x^4 =
      coCxx x y z * qa x y z +
      coCxy x y z * qb x y z +
      coCxz x y z * qe x y z +
      coCxt x y z * qf x y z := by
  unfold coCxx coCxy coCxz coCxt qa qb qe qf
  ring

def coCyx (x y z : R) : R :=
    (2)*x^2 +
    (3)*x*y +
    (-6)*y^2 +
    (3)*y*z +
    (-1)*z^2

def coCyy (x y z : R) : R :=
    (-2)*x^2 +
    (-7)*x*y +
    (-2)*x*z +
    (-5)*y*z

def coCyz (x y z : R) : R :=
    x*y +
    (-1)*x*z

def coCyt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certCy (x y z : R) :
    (30 : R) * y^4 =
      coCyx x y z * qa x y z +
      coCyy x y z * qb x y z +
      coCyz x y z * qe x y z +
      coCyt x y z * qf x y z := by
  unfold coCyx coCyy coCyz coCyt qa qb qe qf
  ring

def coCzx (x y z : R) : R :=
    (14)*x*z +
    (18)*y*z +
    (-3)*z^2

def coCzy (x y z : R) : R :=
    (-10)*x*z +
    (-30)*y*z +
    (-5)*z^2

def coCzz (x y z : R) : R :=
    (4)*x^2 +
    (8)*x*y +
    (2)*x*z +
    (-5)*z^2

def coCzt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certCz (x y z : R) :
    (5 : R) * z^4 =
      coCzx x y z * qa x y z +
      coCzy x y z * qb x y z +
      coCzz x y z * qe x y z +
      coCzt x y z * qf x y z := by
  unfold coCzx coCzy coCzz coCzt qa qb qe qf
  ring


end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
end
