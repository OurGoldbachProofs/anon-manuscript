import AlgebraicLifting.MultiResultant.Dixon

/-! Independent weights for the three blocks of coefficients. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.MultiResultant

open EffectiveNS.Biprojective Finset MvPolynomial
namespace Dixon

variable {a b : ℕ}

def weights (a b : ℕ) (w : Fin 3 → ℕ) (i : Index (degs a b)) := w i.1

theorem entry_weights (w : Fin 3 → ℕ) (p q : Side a b) :
    IsWeightedHomogeneous (weights a b w)
      (matrix (X : Index (degs a b) → CoeffRing (degs a b)) p q) (w 0 + w 1 + w 2) := by
  rw [matrix, Matrix.of_apply]
  apply IsWeightedHomogeneous.sum
  intro u _
  apply IsWeightedHomogeneous.sum
  intro v _
  apply IsWeightedHomogeneous.sum
  intro t _
  rw [← map_intCast (C : ℤ →+* CoeffRing (degs a b)),mul_comm _ (C _)]
  have h := isWeightedHomogeneous_X ℤ (weights a b w)
  exact (((h ⟨0,u⟩).mul (h ⟨1,v⟩)).mul (h ⟨2,t⟩)).C_mul _

theorem dixon_homogeneous (a b : ℕ) (w : Fin 3 → ℕ) :
    IsWeightedHomogeneous (weights a b w) (dixonDet a b) (2*a*b*(w 0+w 1+w 2)) := by
  unfold dixonDet
  rw [Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ _
  rw [← map_intCast (C : ℤ →+* CoeffRing (degs a b))]
  apply IsWeightedHomogeneous.C_mul
  have he : 2*a*b*(w 0+w 1+w 2) = ∑ _ : Side a b, (w 0+w 1+w 2) := by
    rw [sum_const,card_univ,size,smul_eq_mul]
  rw [he]
  exact IsWeightedHomogeneous.prod _ _ (fun _ => w 0+w 1+w 2)
    (fun p _ => entry_weights w (σ p) p)

theorem resultant_homogeneous (ha : 0 < a) (hb : 0 < b) (w : Fin 3 → ℕ) :
    IsWeightedHomogeneous (weights a b w)
      (EffectiveNS.Biprojective.resultant (degs a b)
        (EffectiveNS.Biprojective.meets_of_pos (positive_table ha hb))) (2*a*b*(w 0+w 1+w 2)) := by
  have h := dixon_homogeneous a b w
  rcases dixon_det_eq_resultant ha hb with he|he
  · rwa [he] at h
  rw [he] at h
  simpa only [neg_neg] using h.neg

theorem exact_weights (ha : 0 < a) (hb : 0 < b) (w : Fin 3 → ℕ) :
    weightedTotalDegree (weights a b w) (dixonDet a b) = 2*a*b*(w 0+w 1+w 2) := by
  have h := (dixon_homogeneous a b w).weighted_total_degree (dixon_nonzero ha hb)
  rwa [weightedTotalDegree_coe _ _ (dixon_nonzero ha hb),WithBot.coe_eq_coe] at h

theorem dixon_multidegree (ha : 0 < a) (hb : 0 < b) (j : Fin 3) :
    weightedTotalDegree (weights a b (Pi.single j 1)) (dixonDet a b) = 2*a*b := by
  rw [exact_weights ha hb]
  fin_cases j <;> simp

theorem dixon_total_degree (ha : 0 < a) (hb : 0 < b) :
    (dixonDet a b).totalDegree = 6*a*b := by
  have h := exact_weights ha hb (fun _ => 1)
  change weightedTotalDegree (1 : Index (degs a b) → ℕ) (dixonDet a b) = _ at h
  rw [weightedTotalDegree_one] at h
  exact h.trans (by ring)

end Dixon
end AlgebraicLifting.MultiResultant
