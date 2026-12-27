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

def coDxx (x y _z : R) : R :=
    (5)*x^2 +
    x*y

def coDxy (x _y _z : R) : R :=
    x^2

def coDxz (x y _z : R) : R :=
    (4)*x^2 +
    x*y

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certDx (x y z : R) :
    (38 : R) * x^4 =
      coDxx x y z * qa x y z +
      coDxy x y z * qb x y z +
      coDxz x y z * qc x y z := by
  unfold coDxx coDxy coDxz qa qb qc
  ring

def coDyx (x y _z : R) : R :=
    (-12)*x^2 +
    (9)*x*y +
    (19)*y^2

def coDyy (x y _z : R) : R :=
    (-48)*x^2 +
    (19)*y^2

def coDyz (x y _z : R) : R :=
    (36)*x^2 +
    (9)*x*y

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certDy (x y z : R) :
    (38 : R) * y^4 =
      coDyx x y z * qa x y z +
      coDyy x y z * qb x y z +
      coDyz x y z * qc x y z := by
  unfold coDyx coDyy coDyz qa qb qc
  ring

def coDzx (x y z : R) : R :=
    (43)*x^2 +
    x*y +
    (38)*z^2

def coDzy (x y _z : R) : R :=
    (305)*x^2 +
    (76)*y^2

def coDzz (x y _z : R) : R :=
    (4)*x^2 +
    x*y

set_option maxHeartbeats 56000000 in
set_option maxRecDepth 6000 in
theorem certDz (x y z : R) :
    (38 : R) * z^4 =
      coDzx x y z * qa x y z +
      coDzy x y z * qb x y z +
      coDzz x y z * qc x y z := by
  unfold coDzx coDzy coDzz qa qb qc
  ring


end Sextic
end K3HassePrincipleAndAllOrderFibrations
end
