import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiExtract

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Wide

variable {m r p : ℕ}

abbrev Y (m r : ℕ) := Fin m × Fin r
abbrev R (m r p : ℕ) := MvPolynomial (Y m r) (ZMod p)

def B (m r p : ℕ) (a : Fin m) : R m r p := 1 + ∑ j, MvPolynomial.X (a,j)

def base (r p : ℕ) (i : Anti.I m) : MvPolynomial (Anti.I m) (R m r p) :=
  MvPolynomial.C (B m r p i.1) * (if i.2 then -1 else 1) * MvPolynomial.X (i.1,!i.2)

def coef (r p : ℕ) (d : Anti.I m ≃ Fin (2 * m)) (σ : Equiv.Perm (Anti.I m)) :
    MvPolynomial (Anti.I m) (R m r p) :=
  ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Anti.I m) (R m r p)) *
    ∏ i, MvPolynomial.X i ^ (2 * m - 1 - Anti.power d σ i)

end Lec.Wide
