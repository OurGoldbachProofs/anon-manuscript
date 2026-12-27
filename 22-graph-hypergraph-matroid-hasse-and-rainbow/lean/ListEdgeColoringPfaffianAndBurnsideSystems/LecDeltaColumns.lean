import ListEdgeColoringPfaffianAndBurnsideSystems.LecDeltaAffine
import ListEdgeColoringPfaffianAndBurnsideSystems.LecDeltaPairs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Lec.Delta

variable {I : Type} {p : ℕ} [Fact p.Prime]

def col (d x : I → ZMod p) : Option (I × Bool) → ZMod p
  | none => 0
  | some (i, false) => x i
  | some (i, true) => x i - d i

noncomputable def variablePart (p : ℕ) [Fact p.Prime] : Option (I × Bool) → MvPolynomial I (ZMod p)
  | none => 0
  | some (i, _) => MvPolynomial.X i

theorem variablePart_degree (i : Option (I × Bool)) :
    (variablePart p i).totalDegree ≤ 1 := by
  rcases i with _ | ⟨i, b⟩ <;> simp [variablePart]

theorem col_split (d x : I → ZMod p) (j : Option (I × Bool)) :
    col d x j = MvPolynomial.eval x (variablePart p j) + col d 0 j := by
  rcases j with _ | ⟨i, b⟩
  · simp [col, variablePart]
  cases b <;> simp [col, variablePart, sub_eq_add_neg]

variable (e : Option (I × Bool) ≃ Fin p)

def difference (d x : I → ZMod p) (z : Fin p × Fin p) : ZMod p :=
  col d x (e.symm z.2) - col d x (e.symm z.1)

noncomputable def linearPart (z : Fin p × Fin p) : MvPolynomial I (ZMod p) :=
  variablePart p (e.symm z.2) - variablePart p (e.symm z.1)

theorem difference_split (d x : I → ZMod p) (z : Fin p × Fin p) :
    difference e d x z = MvPolynomial.eval x (linearPart e z) + difference e d 0 z := by
  unfold difference linearPart
  rw [col_split d x _, col_split d x _, map_sub, add_sub_add_comm]

theorem linearPart_degree (z : Fin p × Fin p) :
    (linearPart e z).totalDegree ≤ 1 := by
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (variablePart_degree _) (variablePart_degree _))

theorem difference_chord (d x : I → ZMod p) (i : I) :
    difference e d x (chord e i) = d i * difference e 1 0 (chord e i) := by
  simp only [difference, chord]
  split <;> simp [col]

variable [Fintype I] [DecidableEq I]

theorem sum_rest (d : I → ZMod p) :
    (∑ x : I → ZMod p, ∏ z ∈ rest e, difference e d x z) =
    ∑ x : I → ZMod p, ∏ z ∈ rest e, MvPolynomial.eval x (linearPart e z) := by
  have hs : (rest e).card ≤ Fintype.card I * (Fintype.card (ZMod p) - 1) := by
    rw [rest_card, ZMod.card]
  calc
    _ = ∑ x : I → ZMod p, ∏ z ∈ rest e,
          (MvPolynomial.eval x (linearPart e z) + difference e d 0 z) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact Finset.prod_congr rfl fun z _ => difference_split e d x z
    _ = _ := sum_affine _ _ _ (fun z _ => linearPart_degree e z) hs

end Lec.Delta
