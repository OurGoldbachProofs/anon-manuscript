import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3HassePrincipleAndAllOrderFibrations
namespace Sextic

open MvPolynomial
variable {R : Type*} [CommRing R]

def qa (x y z : R) : R :=
    (7)*x^2 +
    (2)*y^2 +
    z^2

def qb (x _y z : R) : R :=
    (-1)*x^2 +
    (-1)*z^2

def qc (x y z : R) : R :=
    x^2 +
    (-2)*x*y +
    (-2)*y^2 +
    (-1)*z^2

def qd (x y z : R) : R :=
    (2)*x^2 +
    (-1)*x*y +
    x*z +
    y^2

def qe (x y z : R) : R :=
    x^2 +
    (2)*x*y +
    (-1)*y^2 +
    (-1)*y*z

def qf (x y z : R) : R :=
    x^2 +
    (-1)*x*z +
    (-1)*y*z +
    (2)*z^2

def dx (x y z : R) : R :=
    (78)*x^5 +
    (-180)*x^4*y +
    (-40)*x^4*z +
    (-4)*x^3*y^2 +
    (-48)*x^3*y*z +
    (108)*x^3*z^2 +
    (-30)*x^2*y^3 +
    (-6)*x^2*y^2*z +
    (-36)*x^2*y*z^2 +
    (-114)*x^2*z^3 +
    (-16)*x*y^4 +
    (-8)*x*y^3*z +
    (6)*x*y^2*z^2 +
    (-56)*x*y*z^3 +
    (50)*x*z^4 +
    (2)*y^5 +
    (-8)*y^3*z^2 +
    (-8)*y^2*z^3 +
    (4)*y*z^4 +
    (-4)*z^5

def dy (x y z : R) : R :=
    (-36)*x^5 +
    (-2)*x^4*y +
    (-12)*x^4*z +
    (-30)*x^3*y^2 +
    (-4)*x^3*y*z +
    (-12)*x^3*z^2 +
    (-32)*x^2*y^3 +
    (-12)*x^2*y^2*z +
    (6)*x^2*y*z^2 +
    (-28)*x^2*z^3 +
    (10)*x*y^4 +
    (-24)*x*y^2*z^2 +
    (-16)*x*y*z^3 +
    (4)*x*z^4 +
    (-12)*y^5 +
    (-10)*y^4*z +
    (-8)*y^3*z^2 +
    (-18)*y^2*z^3 +
    (8)*y*z^4 +
    (-4)*z^5

def dz (x y z : R) : R :=
    (-8)*x^5 +
    (-12)*x^4*y +
    (54)*x^4*z +
    (-2)*x^3*y^2 +
    (-24)*x^3*y*z +
    (-114)*x^3*z^2 +
    (-4)*x^2*y^3 +
    (6)*x^2*y^2*z +
    (-84)*x^2*y*z^2 +
    (100)*x^2*z^3 +
    (-16)*x*y^3*z +
    (-24)*x*y^2*z^2 +
    (16)*x*y*z^3 +
    (-20)*x*z^4 +
    (-2)*y^5 +
    (-4)*y^4*z +
    (-18)*y^3*z^2 +
    (16)*y^2*z^3 +
    (-20)*y*z^4 +
    (18)*z^5

def ab (x y z : R) : R :=
    (11)*x^4 +
    (-4)*x^3*y +
    (4)*x^3*z +
    (7)*x^2*y^2 +
    (-2)*x^2*y*z +
    (9)*x^2*z^2 +
    (-2)*x*y^3 +
    (2)*x*y^2*z +
    y^4 +
    (2)*y^2*z^2 +
    z^4

def ac (x y z : R) : R :=
    (-6)*x^4 +
    (18)*x^3*y +
    (14)*x^2*y^2 +
    (-2)*x^2*y*z +
    (6)*x^2*z^2 +
    (-4)*x*y^2*z +
    (2)*x*y*z^2 +
    (5)*y^4 +
    (2)*y^3*z +
    (5)*y^2*z^2 +
    z^4

def bc (x y z : R) : R :=
    (2)*x^4 +
    (-2)*x^3*y +
    (-2)*x^3*z +
    (-2)*x^2*y^2 +
    (-2)*x^2*y*z +
    (5)*x^2*z^2 +
    (-4)*x*z^3 +
    (-1)*y^2*z^2 +
    (-4)*y*z^3 +
    (3)*z^4

def form (x y z : R) : R :=
    (13)*x^6 +
    (-36)*x^5*y +
    (-8)*x^5*z +
    (-1)*x^4*y^2 +
    (-12)*x^4*y*z +
    (27)*x^4*z^2 +
    (-10)*x^3*y^3 +
    (-2)*x^3*y^2*z +
    (-12)*x^3*y*z^2 +
    (-38)*x^3*z^3 +
    (-8)*x^2*y^4 +
    (-4)*x^2*y^3*z +
    (3)*x^2*y^2*z^2 +
    (-28)*x^2*y*z^3 +
    (25)*x^2*z^4 +
    (2)*x*y^5 +
    (-8)*x*y^3*z^2 +
    (-8)*x*y^2*z^3 +
    (4)*x*y*z^4 +
    (-4)*x*z^5 +
    (-2)*y^6 +
    (-2)*y^5*z +
    (-2)*y^4*z^2 +
    (-6)*y^3*z^3 +
    (4)*y^2*z^4 +
    (-4)*y*z^5 +
    (3)*z^6

def disc (a b c d e f : R) : R := a*f^2+b*e^2+c*d^2-a*b*c-2*d*e*f

theorem asMatrix (a b c d e f : R) :
    disc a b c d e f = -(!![a,d,e;d,b,f;e,f,c] : Matrix (Fin 3) (Fin 3) R).det := by
  simp [Matrix.det_fin_three, disc]
  ring

set_option maxHeartbeats 6000000 in
theorem determinant (x y z : R) :
    form x y z = disc (qa x y z) (qb x y z) (qc x y z) (qd x y z) (qe x y z) (qf x y z) := by
  unfold form disc qa qb qc qd qe qf
  ring

theorem minor_ab (x y z : R) :
    ab x y z = (qd x y z)^2 - qa x y z * qb x y z := by
  unfold ab qa qb qd
  ring

theorem minor_ac (x y z : R) :
    ac x y z = (qe x y z)^2 - qa x y z * qc x y z := by
  unfold ac qa qc qe
  ring

theorem minor_bc (x y z : R) :
    bc x y z = (qf x y z)^2 - qb x y z * qc x y z := by
  unfold bc qb qc qf
  ring

abbrev Poly := MvPolynomial (Fin 3) ℚ
theorem derivNat (i : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : Poly) = 0 := Derivation.map_natCast _ n
def branch : Poly := form (X 0) (X 1) (X 2)
def gradient : Ideal Poly := Ideal.span (Set.range fun i => pderiv i branch)
theorem partial_mem (i : Fin 3) : pderiv i branch ∈ gradient := Ideal.subset_span ⟨i,rfl⟩

set_option maxHeartbeats 6000000 in
theorem partial_x : pderiv 0 branch = dx (X 0) (X 1) (X 2) := by
  simp [branch,form,derivNat,dx]
  ring

set_option maxHeartbeats 6000000 in
theorem partial_y : pderiv 1 branch = dy (X 0) (X 1) (X 2) := by
  simp [branch,form,derivNat,dy]
  ring

set_option maxHeartbeats 6000000 in
theorem partial_z : pderiv 2 branch = dz (X 0) (X 1) (X 2) := by
  simp [branch,form,derivNat,dz]
  ring


end Sextic
end K3HassePrincipleAndAllOrderFibrations
end
