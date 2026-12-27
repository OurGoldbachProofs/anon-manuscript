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

def coAxx (x y z : R) : R :=
    (77)*x^2 +
    (-74)*x*y +
    (760)*y^2 +
    (-228)*y*z

def coAxy (x y _z : R) : R :=
    (221)*x*y +
    (228)*y^2

def coAxz (x y z : R) : R :=
    (372)*x^2 +
    (-375)*x*y +
    (-221)*x*z +
    (-1672)*y^2

def coAxt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certAx (x y z : R) :
    (77 : R) * x^4 =
      coAxx x y z * qb x y z +
      coAxy x y z * qc x y z +
      coAxz x y z * qd x y z +
      coAxt x y z * qe x y z := by
  unfold coAxx coAxy coAxz coAxt qb qc qd qe
  ring

def coAyx (x y z : R) : R :=
    (-8)*x*y +
    y^2 +
    (-8)*y*z

def coAyy (x y _z : R) : R :=
    x*y +
    (8)*y^2

def coAyz (x y z : R) : R :=
    (9)*x^2 +
    (-1)*x*y +
    (-1)*x*z +
    (-33)*y^2

def coAyt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certAy (x y z : R) :
    (77 : R) * y^4 =
      coAyx x y z * qb x y z +
      coAyy x y z * qc x y z +
      coAyz x y z * qd x y z +
      coAyt x y z * qe x y z := by
  unfold coAyx coAyy coAyz coAyt qb qc qd qe
  ring

def coAzx (x y z : R) : R :=
    (154)*x^2 +
    (-151)*x*y +
    (-1550)*y^2 +
    (-536)*y*z +
    (-77)*z^2

def coAzy (x y z : R) : R :=
    (154)*x^2 +
    (-241)*x*y +
    (-465)*y^2 +
    (77)*z^2

def coAzz (x y z : R) : R :=
    (64)*x^2 +
    (-144)*x*y +
    (164)*x*z +
    (407)*y^2

def coAzt (_x _y _z : R) : R :=
    0

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certAz (x y z : R) :
    (77 : R) * z^4 =
      coAzx x y z * qb x y z +
      coAzy x y z * qc x y z +
      coAzz x y z * qd x y z +
      coAzt x y z * qe x y z := by
  unfold coAzx coAzy coAzz coAzt qb qc qd qe
  ring


end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
end
