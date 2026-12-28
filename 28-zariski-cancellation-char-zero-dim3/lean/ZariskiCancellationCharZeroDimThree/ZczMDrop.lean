import ZariskiCancellationCharZeroDimThree.ZczCEquation
import ZariskiCancellationCharZeroDimThree.ZczCylinder
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree.Compression

noncomputable section

variable (k : Type) [CommRing k]

def form (s f j v : MvPolynomial (Fin 4) k) (p : MvPolynomial (Fin 4) k) :=
  (s^2+v+p^2*f)^2*f-(1+2*s*(s^2+v+p^2*f))*j-p^2*j^2

def equation (v d : k) : MvPolynomial (Fin 4) k :=
  form k (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
    (MvPolynomial.C v) (MvPolynomial.X 0) - MvPolynomial.X 0 * MvPolynomial.C d

variable {k}

abbrev Drop (v d : k) := Charts.Hyp (equation k v d)
abbrev Tube (v d : k) := Polynomial (Drop v d)
def P (v d : k) := Charts.base (equation k v d) 0
def S (v d : k) := Charts.base (equation k v d) 1
def F (v d : k) := Charts.base (equation k v d) 2
def J (v d : k) := Charts.base (equation k v d) 3
def X (v d : k) := S v d^2 + algebraMap k (Tube v d) v + P v d^2*F v d
def Y (v d : k) := S v d + X v d*(X v d-algebraMap k (Tube v d) v)
def Z (v d : k) := S v d*X v d+P v d^2*J v d

theorem evaluate (v d : k) {R : Type} [CommRing R] [Algebra k R] (a : Fin 4 → R) :
    let x := a 1^2 + algebraMap k R v + a 0^2*a 2
    MvPolynomial.aeval a (equation k v d) =
      x^2*a 2-(1+2*a 1*x)*a 3-a 0^2*a 3^2-a 0*algebraMap k R d := by
  simp [equation, form, map_ofNat]

theorem key {R : Type} [CommRing R] (p s f j v : R) :
    let x := s^2 + v + p^2*f
    let y := s + x*(x-v)
    let z := s*x + p^2*j
    x*y-z*(z+1) = p^2*(x^2*f-(1+2*s*x)*j-p^2*j^2) := by
  dsimp
  ring

theorem det (v d : k) :
    X v d*Y v d = Z v d*(Z v d+1) + P v d^3*algebraMap k (Tube v d) d := by
  have h := (evaluate v d (R := Tube v d) (Charts.base (equation k v d))).symm.trans
    (Charts.base_zero (equation k v d))
  have hh := sub_eq_zero.mp h
  change X v d^2*F v d-(1+2*S v d*X v d)*J v d-P v d^2*J v d^2 = P v d*algebraMap k (Tube v d) d at hh
  apply sub_eq_iff_eq_add'.mp
  change X v d*Y v d-Z v d*(Z v d+1) = _
  exact (key (P v d) (S v d) (F v d) (J v d) (algebraMap k (Tube v d) v)).trans
    (by unfold X at hh; rw [hh]; ring)

end

end ZariskiCancellationCharZeroDimThree.Compression
