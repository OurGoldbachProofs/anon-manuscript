import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculantPower
import ListEdgeColoringPfaffianAndBurnsideSystems.LecEndOrder
import ListEdgeColoringPfaffianAndBurnsideSystems.LecSkewSpecialize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant.Power


variable {n m d : ℕ} [NeZero n] {R : Type} [CommRing R]
  (J : Anti.I m ≃ Option (Fin d)) (e : Anti.I m ≃ NZ n) (w : ZMod n → R)

def labels (f : Complete.Edge d) : R :=
  w ((e (Minus.ends J f true)).val - (e (Minus.ends J f false)).val)

def pf : R := MvPolynomial.eval (labels J e w) (Sign.pfaffian J R (Complete.flags d))

omit [NeZero n] in
theorem incidence_minor (hz : w 0 = 0) (hw : ∀ z, w (-z) = -w z) :
    Skew.incidence (Minus.ends J) (labels J e w) = (minor w).submatrix e e := by
  ext i j
  change _ = w ((e j).val - (e i).val)
  by_cases h : i = j
  · subst j
    have h₀ := (Skew.incidence_alt J (Complete.flags d) (labels J e w)).1 i
    rw [sub_self,hz]
    exact h₀
  obtain ⟨⟨f,b⟩,⟨hi,hj⟩,hu⟩ := Minus.arrow J h
  let term (z : Complete.Edge d × Bool) : R :=
    if Minus.ends J z.1 z.2 = i ∧ Minus.ends J z.1 (!z.2) = j then
      Skew.eps z.2 * labels J e w z.1 else 0
  trans ∑ z, term z
  · rw [Fintype.sum_prod_type]
    rfl
  rw [Fintype.sum_eq_single (f,b)]
  · change (if Minus.ends J f b = i ∧ Minus.ends J f (!b) = j then
        Skew.eps b * labels J e w f else 0) = _
    rw [ite_eq_left ⟨hi,hj⟩, ← hi, ← hj]
    cases b
    · simp [Skew.eps,labels]
    simp only [labels, Skew.eps, ↓reduceIte, Bool.not_true, neg_one_mul]
    rw [← hw,neg_sub]
  intro z hne
  exact ite_eq_right (fun hz' => hne (hu z hz'))

theorem pf_sq (hz : w 0 = 0) (hw : ∀ z, w (-z) = -w z) :
    pf J e w ^ 2 = (minor w).det := by
  rw [pf, ← map_pow, ← Skew.graph_det, RingHom.map_det, Skew.graphMatrix,
    Skew.map_incidence]
  have h : MvPolynomial.eval (labels J e w) ∘ MvPolynomial.X = labels J e w :=
    funext fun _ => MvPolynomial.eval_X _
  rw [h]
  rw [← Matrix.det_submatrix_equiv_self e (minor w), ← incidence_minor J e w hz hw]

end Lec.Circulant.Power

