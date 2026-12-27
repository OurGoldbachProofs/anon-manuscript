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

def coDxx (x y z : R) : R :=
    (37)*x^2 +
    (-1219)*x*y +
    (-1429)*x*z +
    (-1326)*y*z +
    (442)*z^2

def coDxy (x y z : R) : R :=
    (1727)*x^2 +
    (3285)*x*y +
    (950)*x*z +
    (2210)*y*z

def coDxz (x y z : R) : R :=
    (987)*x^2 +
    (376)*x*y +
    (-442)*x*z

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certDx (x y z : R) :
    (777 : R) * x^4 =
      coDxx x y z * qa x y z +
      coDxy x y z * qb x y z +
      coDxz x y z * qc x y z := by
  unfold coDxx coDxy coDxz qa qb qc
  ring

def coDyx (x y z : R) : R :=
    (185)*x^2 +
    (16)*x*y +
    (-110)*x*z +
    (-777)*y^2 +
    (48)*y*z +
    (-16)*z^2

def coDyy (x y z : R) : R :=
    (-59)*x^2 +
    (-249)*x*y +
    (-59)*x*z +
    (-80)*y*z

def coDyz (x y z : R) : R :=
    (126)*x^2 +
    (11)*x*y +
    (16)*x*z

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certDy (x y z : R) :
    (3885 : R) * y^4 =
      coDyx x y z * qa x y z +
      coDyy x y z * qb x y z +
      coDyz x y z * qc x y z := by
  unfold coDyx coDyy coDyz qa qb qc
  ring

def coDzx (x y z : R) : R :=
    (2146)*x^2 +
    (110)*x*y +
    (1510)*x*z +
    (5769)*y*z +
    (1444)*z^2

def coDzy (x y z : R) : R :=
    (-2510)*x^2 +
    (-6730)*x*y +
    (-5100)*x*z +
    (-9615)*y*z +
    (-1295)*z^2

def coDzz (x y z : R) : R :=
    (-364)*x^2 +
    (-1964)*x*y +
    (-1444)*x*z +
    (1295)*z^2

set_option maxHeartbeats 45000000 in
set_option maxRecDepth 6000 in
theorem certDz (x y z : R) :
    (1295 : R) * z^4 =
      coDzx x y z * qa x y z +
      coDzy x y z * qb x y z +
      coDzz x y z * qc x y z := by
  unfold coDzx coDzy coDzz qa qb qc
  ring


end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
end
