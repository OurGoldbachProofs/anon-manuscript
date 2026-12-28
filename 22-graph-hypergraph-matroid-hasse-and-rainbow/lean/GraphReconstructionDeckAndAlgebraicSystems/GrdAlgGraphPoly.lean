import GraphReconstructionDeckAndAlgebraicSystems.GrdAlgDerivative
import GraphReconstructionDeckAndAlgebraicSystems.GrdVertex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def algChi (G : SimpleGraph V) : Polynomial ℤ := by
  classical
  exact (G.adjMatrix ℤ).charpoly

theorem algChiAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    algChi G = (G.adjMatrix ℤ).charpoly := by
  unfold algChi
  congr

noncomputable def algCardChi (G : SimpleGraph V) (v : V) : Polynomial ℤ :=
  algChi (G.induce {a | a ≠ v})

theorem algCardPrincipal (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    algCardChi G v =
      ((G.adjMatrix ℤ).submatrix (fun a : {i // i ≠ v} => a.val)
        (fun a : {i // i ≠ v} => a.val)).charpoly := by
  rw [algCardChi, algChiAdj]
  congr 1

theorem algTutteDerivative (G : SimpleGraph V) :
    Polynomial.derivative (algChi G) = ∑ v, algCardChi G v := by
  classical
  simp only [algChiAdj, algCharpolyDerivative, algCardPrincipal]

theorem algPolyCardIso {G H : SimpleGraph V} {v w : V} (h : CardIso G H v w) :
    algCardChi G v = algCardChi H w := by
  classical
  obtain ⟨p, rfl, e⟩ := h
  let q : {x // x ≠ v} ≃ {x // x ≠ p v} :=
    Equiv.subtypeEquiv p (fun x => (not_congr p.injective.eq_iff).symm)
  rw [algCardPrincipal, algCardPrincipal, ← Matrix.charpoly_reindex q.symm]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    SimpleGraph.adjMatrix_apply]
  exact if_congr (e _ _ i.property j.property) rfl rfl

theorem algDerivativeReconstructible {G H : SimpleGraph V} (h : SameVDeck G H) :
    Polynomial.derivative (algChi G) = Polynomial.derivative (algChi H) := by
  obtain ⟨p,hp⟩ := h
  rw [algTutteDerivative, algTutteDerivative, ← Equiv.sum_comp p (algCardChi H)]
  exact Finset.sum_congr rfl fun v _ => algPolyCardIso (hp v)

end GraphReconstructionDeckAndAlgebraicSystems

namespace GraphReconstructionDeckAndAlgebraicSystems

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

theorem algDifferenceConstant {P Q : Polynomial ℤ}
    (h : Polynomial.derivative P = Polynomial.derivative Q) :
    P - Q = Polynomial.C (P.coeff 0 - Q.coeff 0) := by
  rw [← Polynomial.coeff_sub]
  apply Polynomial.eq_C_of_derivative_eq_zero
  rw [map_sub, h, sub_self]

theorem algPositiveCoefficients {P Q : Polynomial ℤ}
    (h : Polynomial.derivative P = Polynomial.derivative Q) (k : ℕ) :
    P.coeff (k + 1) = Q.coeff (k + 1) := by
  have e := congrArg (fun f : Polynomial ℤ => f.coeff (k+1)) (algDifferenceConstant h)
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, sub_eq_zero] using e

theorem algChiCoefficients (h : SameVDeck G H) (k : ℕ) :
    (algChi G).coeff (k+1) = (algChi H).coeff (k+1) :=
  algPositiveCoefficients (algDerivativeReconstructible h) k

theorem algCharacteristicEquivalence [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : SameVDeck G H) :
    algChi G = algChi H ↔ (G.adjMatrix ℤ).det = (H.adjMatrix ℤ).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
    ← algChiAdj, ← algChiAdj]
  constructor
  · intro he
    rw [he]
  intro he
  apply sub_eq_zero.mp
  rw [algDifferenceConstant (algDerivativeReconstructible h),
    mul_left_cancel₀ (by simp) he, sub_self, map_zero]

theorem algCharacteristicSingular [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : SameVDeck G H) (hg : (G.adjMatrix ℤ).det = 0) (hh : (H.adjMatrix ℤ).det = 0) :
    algChi G = algChi H :=
  (algCharacteristicEquivalence h).mpr (hg.trans hh.symm)

end GraphReconstructionDeckAndAlgebraicSystems
