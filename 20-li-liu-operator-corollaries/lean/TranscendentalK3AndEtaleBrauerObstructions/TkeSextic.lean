import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace TranscendentalK3AndEtaleBrauerObstructions
namespace Sextic

open MvPolynomial
variable {R : Type*} [CommRing R]

def qa (x y z : R) : R :=
    x^2 +
    x*y +
    x*z +
    (-5)*y^2

def qb (x y z : R) : R :=
    x^2 +
    (-1)*x*y +
    (-3)*y^2 +
    y*z

def qc (x y z : R) : R :=
    (-1)*x^2 +
    (10)*y^2 +
    y*z +
    z^2

def qd (x y z : R) : R :=
    x*y +
    y*z

def qe (x y z : R) : R :=
    (-1)*x*z +
    (-1)*y*z +
    (-1)*z^2

def qf (x y z : R) : R :=
    (-1)*x*y +
    (-1)*z^2

def dx (x y z : R) : R :=
    (6)*x^5 +
    (5)*x^4*z +
    (-76)*x^3*y^2 +
    (-4)*x^3*y*z +
    (9)*x^2*y^3 +
    (-45)*x^2*y^2*z +
    (9)*x^2*y*z^2 +
    (3)*x^2*z^3 +
    (220)*x*y^4 +
    (6)*x*y^3*z +
    (6)*x*y^2*z^2 +
    (2)*x*y*z^3 +
    (4)*x*z^4 +
    (-20)*y^5 +
    (38)*y^4*z +
    (-27)*y^3*z^2 +
    (-7)*y^2*z^3 +
    (-3)*y*z^4 +
    z^5

def dy (x y z : R) : R :=
    (-38)*x^4*y +
    (-1)*x^4*z +
    (9)*x^3*y^2 +
    (-30)*x^3*y*z +
    (3)*x^3*z^2 +
    (440)*x^2*y^3 +
    (9)*x^2*y^2*z +
    (6)*x^2*y*z^2 +
    x^2*z^3 +
    (-100)*x*y^4 +
    (152)*x*y^3*z +
    (-81)*x*y^2*z^2 +
    (-14)*x*y*z^3 +
    (-3)*x*z^4 +
    (-900)*y^5 +
    (175)*y^4*z +
    (-12)*y^3*z^2 +
    (3)*y^2*z^3 +
    (-14)*y*z^4 +
    (-1)*z^5

def dz (x y z : R) : R :=
    x^5 +
    (-1)*x^4*y +
    (-15)*x^3*y^2 +
    (6)*x^3*y*z +
    (3)*x^3*z^2 +
    (3)*x^2*y^3 +
    (6)*x^2*y^2*z +
    (3)*x^2*y*z^2 +
    (8)*x^2*z^3 +
    (38)*x*y^4 +
    (-54)*x*y^3*z +
    (-21)*x*y^2*z^2 +
    (-12)*x*y*z^3 +
    (5)*x*z^4 +
    (35)*y^5 +
    (-6)*y^4*z +
    (3)*y^3*z^2 +
    (-28)*y^2*z^3 +
    (-5)*y*z^4

def ab (x y z : R) : R :=
    (-1)*x^4 +
    (-1)*x^3*z +
    (10)*x^2*y^2 +
    (-2)*x*y^3 +
    (4)*x*y^2*z +
    (-1)*x*y*z^2 +
    (-15)*y^4 +
    (5)*y^3*z +
    y^2*z^2

def ac (x y z : R) : R :=
    x^4 +
    x^3*y +
    x^3*z +
    (-15)*x^2*y^2 +
    (-1)*x^2*y*z +
    (-10)*x*y^3 +
    (-11)*x*y^2*z +
    x*z^3 +
    (50)*y^4 +
    (5)*y^3*z +
    (6)*y^2*z^2 +
    (2)*y*z^3 +
    z^4

def bc (x y z : R) : R :=
    x^4 +
    (-1)*x^3*y +
    (-12)*x^2*y^2 +
    (-1)*x^2*z^2 +
    (10)*x*y^3 +
    x*y^2*z +
    (3)*x*y*z^2 +
    (30)*y^4 +
    (-7)*y^3*z +
    (2)*y^2*z^2 +
    (-1)*y*z^3 +
    z^4

def form (x y z : R) : R :=
    x^6 +
    x^5*z +
    (-19)*x^4*y^2 +
    (-1)*x^4*y*z +
    (3)*x^3*y^3 +
    (-15)*x^3*y^2*z +
    (3)*x^3*y*z^2 +
    x^3*z^3 +
    (110)*x^2*y^4 +
    (3)*x^2*y^3*z +
    (3)*x^2*y^2*z^2 +
    x^2*y*z^3 +
    (2)*x^2*z^4 +
    (-20)*x*y^5 +
    (38)*x*y^4*z +
    (-27)*x*y^3*z^2 +
    (-7)*x*y^2*z^3 +
    (-3)*x*y*z^4 +
    x*z^5 +
    (-150)*y^6 +
    (35)*y^5*z +
    (-3)*y^4*z^2 +
    y^3*z^3 +
    (-7)*y^2*z^4 +
    (-1)*y*z^5


def disc (a b c d e f : R) : R := a*f^2+b*e^2+c*d^2-a*b*c-2*d*e*f

theorem asMatrix (a b c d e f : R) :
    disc a b c d e f = -(!![a,d,e;d,b,f;e,f,c] : Matrix (Fin 3) (Fin 3) R).det := by
  simp [Matrix.det_fin_three, disc]
  ring

set_option maxHeartbeats 3000000 in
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

set_option maxHeartbeats 2000000 in
theorem partial_x : pderiv 0 branch = dx (X 0) (X 1) (X 2) := by
  simp [branch,form,derivNat,dx]
  ring

set_option maxHeartbeats 2000000 in
theorem partial_y : pderiv 1 branch = dy (X 0) (X 1) (X 2) := by
  simp [branch,form,derivNat,dy]
  ring

set_option maxHeartbeats 2000000 in
theorem partial_z : pderiv 2 branch = dz (X 0) (X 1) (X 2) := by
  simp [branch,form,derivNat,dz]
  ring


end Sextic
end TranscendentalK3AndEtaleBrauerObstructions
end
