import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiPair
import ListEdgeColoringPfaffianAndBurnsideSystems.LecGlynnRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m p : ℕ}

def power (d : I m ≃ Fin (2 * m)) (σ : Equiv.Perm (I m)) (i : I m) : ℕ :=
  (d (σ i)).val

def base (p : ℕ) (i : I m) : MvPolynomial (I m) (ZMod p) :=
  (if i.2 then -1 else 1) * MvPolynomial.X (i.1, !i.2)

def coef (p : ℕ) (d : I m ≃ Fin (2 * m)) (σ : Equiv.Perm (I m)) :
    MvPolynomial (I m) (ZMod p) :=
  ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (I m) (ZMod p)) *
    ∏ i, MvPolynomial.X i ^ (2 * m - 1 - power d σ i)

end Lec.Anti
