import K3HassePrincipleAndAllOrderFibrations.KhfBaseS

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic

open MvPolynomial
variable {R : Type*} [CommRing R]

def coVxx (x y z : R) : R :=
    (-17)*x^2 +
    (12)*x*y +
    (-4)*x*z +
    (8)*y*z +
    z^2

def coVxy (x y z : R) : R :=
    (-40)*x^2 +
    (-4)*x*y +
    (-4)*x*z +
    (30)*y^2 +
    (-13)*y*z +
    (-13)*z^2

def coVxz (x y z : R) : R :=
    (40)*x^2 +
    (-24)*x*y +
    (-8)*x*z +
    (-16)*y*z +
    (-7)*z^2

def coVxt (_x _y z : R) : R :=
    (-14)*z^2

def coVxu (_x y z : R) : R :=
    (-21)*y*z +
    (-7)*z^2

set_option maxHeartbeats 10000000 in
theorem certVx (x y z : R) :
    x^4 =
      coVxx x y z * qa x y z +
      coVxy x y z * qb x y z +
      coVxz x y z * qd x y z +
      coVxt x y z * qe x y z +
      coVxu x y z * qf x y z := by
  unfold coVxx coVxy coVxz coVxt coVxu qa qb qd qe qf
  ring

def coVyx (x y z : R) : R :=
    (231)*x^2 +
    (-369)*x*y +
    (63)*x*z +
    (91)*y^2 +
    (-126)*y*z +
    (66)*z^2

def coVyy (x y z : R) : R :=
    (357)*x^2 +
    (-1197)*x*y +
    (63)*x*z +
    (271)*y^2 +
    (378)*y*z +
    (1482)*z^2

def coVyz (x y z : R) : R :=
    (-630)*x^2 +
    (378)*x*y +
    (126)*x*z +
    (432)*y*z +
    (348)*z^2

def coVyt (x y z : R) : R :=
    (-180)*x*z +
    (180)*y^2 +
    (-204)*z^2

def coVyu (x y z : R) : R :=
    (180)*x*z +
    (504)*y*z +
    (708)*z^2

set_option maxHeartbeats 10000000 in
theorem certVy (x y z : R) :
    2*y^4 =
      coVyx x y z * qa x y z +
      coVyy x y z * qb x y z +
      coVyz x y z * qd x y z +
      coVyt x y z * qe x y z +
      coVyu x y z * qf x y z := by
  unfold coVyx coVyy coVyz coVyt coVyu qa qb qd qe qf
  ring

def coVzx (x y z : R) : R :=
    (-136)*x^2 +
    (12)*x*y +
    (-4)*x*z +
    (8)*y*z +
    (-118)*z^2

def coVzy (x y z : R) : R :=
    (-872)*x^2 +
    (-4)*x*y +
    (-4)*x*z +
    (-208)*y^2 +
    (-13)*y*z +
    (-133)*z^2

def coVzz (x y z : R) : R :=
    (40)*x^2 +
    (-24)*x*y +
    (-8)*x*z +
    (-16)*y*z +
    (-7)*z^2

def coVzt (_x _y z : R) : R :=
    (-14)*z^2

def coVzu (_x y z : R) : R :=
    (-21)*y*z +
    (-7)*z^2

set_option maxHeartbeats 10000000 in
theorem certVz (x y z : R) :
    z^4 =
      coVzx x y z * qa x y z +
      coVzy x y z * qb x y z +
      coVzz x y z * qd x y z +
      coVzt x y z * qe x y z +
      coVzu x y z * qf x y z := by
  unfold coVzx coVzy coVzz coVzt coVzu qa qb qd qe qf
  ring


end Sextic
end K3HassePrincipleAndAllOrderFibrations
end
