import ListEdgeColoringPfaffianAndBurnsideSystems.LecParallelFlags
import ListEdgeColoringPfaffianAndBurnsideSystems.LecWideDirection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Wide


variable {m d : ℕ} (J : Anti.I m ≃ Option (Fin d)) (r p : ℕ)

def M :=
  ((MvPolynomial.sumAlgEquiv (ZMod p) (Complete.Edge d) (Y m r)).toRingHom.comp
    (affineShift (Sum.elim (Minus.offset J p) (fun _ => 0)))).mapMatrix
    (Skew.graphMatrix J (ZMod p) (flags J r))

def old (i j : Anti.I m) : MvPolynomial (Complete.Edge d) (R m r p) :=
  ∑ e, ∑ b : Bool, if Minus.ends J e b = i ∧ Minus.ends J e (!b) = j then
    Skew.eps b * (MvPolynomial.X e + MvPolynomial.C (MvPolynomial.C (Minus.offset J p e))) else 0

def extra (i j : Anti.I m) : MvPolynomial (Complete.Edge d) (R m r p) :=
  ∑ y : Y m r, ∑ b : Bool, if (y.1,b) = i ∧ (y.1,!b) = j then
    Skew.eps b * MvPolynomial.C (MvPolynomial.X y) else 0

theorem M_apply (i j : Anti.I m) : M J r p i j = old J r p i j + extra r p i j := by
  have he (x : MvPolynomial (Complete.Edge d ⊕ Y m r) (ZMod p)) :
      (MvPolynomial.sumAlgEquiv (ZMod p) (Complete.Edge d) (Y m r)).toRingHom x =
        MvPolynomial.sumAlgEquiv (ZMod p) (Complete.Edge d) (Y m r) x := rfl
  unfold M Skew.graphMatrix
  rw [Skew.map_incidence]
  simp only [Skew.incidence, Matrix.of_apply, Fintype.sum_sum_type, Function.comp_apply,
    RingHom.comp_apply, affineShift, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr,
    he, map_add, map_zero, add_zero,
    MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.sumAlgEquiv_X_inl,
    MvPolynomial.sumAlgEquiv_X_inr, target_left, target_right, old, extra]

theorem extra_apply (i j : Anti.I m) :
    extra (d := d) r p i j = if Minus.mate i = j then
      (Skew.eps i.2 : MvPolynomial (Complete.Edge d) (R m r p)) *
        MvPolynomial.C (∑ k : Fin r, MvPolynomial.X (i.1,k)) else 0 := by
  rcases i with ⟨a₀,b₀⟩
  rw [extra,Fintype.sum_prod_type, Fintype.sum_eq_single a₀]
  · rw [map_sum, Finset.mul_sum]
    split
    next h =>
      subst j
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_eq_single b₀]
      · simp [Minus.mate]
      intro b hb
      simp [hb]
    next h =>
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
      refine ite_eq_right (fun he => h ?_)
      simpa [Minus.mate, (Prod.mk.inj he.1).2] using he.2
  intro a ha
  simp [ha]

end Lec.Wide

