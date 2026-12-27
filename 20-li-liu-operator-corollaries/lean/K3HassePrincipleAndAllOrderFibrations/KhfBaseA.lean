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

def coAxx (x y z : R) : R :=
    (-39)*x^2 +
    (-26)*x*y +
    (-1)*x*z +
    (8)*y*z

def coAxy (x y z : R) : R :=
    (9)*x^2 +
    (10)*x*y +
    x*z +
    (-8)*y*z

def coAxz (x y z : R) : R :=
    (58)*x^2 +
    (20)*x*y +
    (-30)*x*z +
    (-16)*y*z

def coAxt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certAx (x y z : R) :
    (164 : R) * x^4 =
      coAxx x y z * qb x y z +
      coAxy x y z * qc x y z +
      coAxz x y z * qd x y z +
      coAxt x y z * qe x y z := by
  unfold coAxx coAxy coAxz coAxt qb qc qd qe
  ring

def coAyx (x y z : R) : R :=
    (50)*x^2 +
    (-35)*x*y +
    (16)*x*z +
    (82)*y^2 +
    (-5)*y*z

def coAyy (x y z : R) : R :=
    (-62)*x^2 +
    (45)*x*y +
    (-16)*x*z +
    (-82)*y^2 +
    (5)*y*z

def coAyz (x y z : R) : R :=
    (56)*x^2 +
    (-74)*x*y +
    (-12)*x*z +
    (10)*y*z

def coAyt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certAy (x y z : R) :
    (164 : R) * y^4 =
      coAyx x y z * qb x y z +
      coAyy x y z * qc x y z +
      coAyz x y z * qd x y z +
      coAyt x y z * qe x y z := by
  unfold coAyx coAyy coAyz coAyt qb qc qd qe
  ring

def coAzx (x y z : R) : R :=
    (125)*x^2 +
    (-26)*x*y +
    (-1)*x*z +
    (8)*y*z +
    (-164)*z^2

def coAzy (x y z : R) : R :=
    (9)*x^2 +
    (10)*x*y +
    x*z +
    (-8)*y*z

def coAzz (x y z : R) : R :=
    (58)*x^2 +
    (20)*x*y +
    (-30)*x*z +
    (-16)*y*z

def coAzt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certAz (x y z : R) :
    (164 : R) * z^4 =
      coAzx x y z * qb x y z +
      coAzy x y z * qc x y z +
      coAzz x y z * qd x y z +
      coAzt x y z * qe x y z := by
  unfold coAzx coAzy coAzz coAzt qb qc qd qe
  ring


end Sextic
end K3HassePrincipleAndAllOrderFibrations
end
