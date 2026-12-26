import AlgebraicLifting.Macaulay.DegreeCount

/-! Exact multidegrees in the universal coefficient ring, and separate scaling after specialization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay
open MvPolynomial Finset Matrix
variable {n : ℕ} {d : Fin n → ℕ}

/-- Weight one on the chosen coefficient family and zero on all others. -/
def familyWeight (d : Fin n → ℕ) (i : Fin n) : CoefIndex d → ℕ :=
  fun s => if s.1 = i then 1 else 0

theorem degree_coefficient (d : Fin n → ℕ) (i j : Fin n) (a : Fin n →₀ ℕ) :
    ((genericForm d j).coeff a).IsWeightedHomogeneous (familyWeight d i)
      (if j = i then 1 else 0) := by
  by_cases ha : a.degree = d j
  · let s : Layer n (d j) 0 := ⟨a,mem_layers.mpr (by rw [add_zero,ha])⟩
    have he : (genericForm d j).coeff a = X ⟨j,s⟩ :=
      coeff_expandLayer (fun t : Layer n (d j) 0 => (X ⟨j,t⟩ : CoefRing d)) s
    rw [he]
    exact isWeightedHomogeneous_X _ (familyWeight d i) ⟨j,s⟩
  rw [(generic_hom d j).coeff_eq_zero ha]
  exact isWeightedHomogeneous_zero _ _ _

theorem degree_principal {α : Type} [Fintype α] [DecidableEq α]
    (d : Fin n → ℕ) (i : Fin n) (g : α → Rows d) :
    ((macaulayMatrix d (genericForm d)).submatrix g g).det.IsWeightedHomogeneous
      (familyWeight d i) (∑ t : α, if first 1 (g t) = i then 1 else 0) := by
  rw [Matrix.det_apply']
  apply IsWeightedHomogeneous.sum
  intro σ _
  rw [← map_intCast (C : ℤ →+* CoefRing d)]
  apply IsWeightedHomogeneous.C_mul
  apply IsWeightedHomogeneous.prod
  intro t _
  rw [submatrix_apply,macaulayMatrix,matrixFor,of_apply,entry,coeff_mul_monomial']
  split
  · rw [mul_one]
    exact degree_coefficient d i _ _
  exact isWeightedHomogeneous_zero _ _ _

theorem degree_product_component {σ : Type} {q : MvPolynomial σ ℤ} {w : σ → ℕ} {a : ℕ}
    (hq : q.IsWeightedHomogeneous w a) (b : ℕ) (p : MvPolynomial σ ℤ) :
    weightedHomogeneousComponent w (a+b) (q*p) = q * weightedHomogeneousComponent w b p := by
  induction p using MvPolynomial.induction_on' with
  | add u v hu hv => rw [mul_add,map_add,hu,hv,map_add,mul_add]
  | monomial s r =>
    have hm := isWeightedHomogeneous_monomial w s r rfl
    simp only [weightedHomogeneousComponent_of_mem (hq.mul hm),weightedHomogeneousComponent_of_mem hm,
      add_right_inj,mul_ite,mul_zero]

theorem degree_numerator_ne (d : Fin n → ℕ) :
    (macaulayMatrix d (genericForm d)).det ≠ 0 := by
  intro hz
  have h := congrArg (specialize d (powers d : Fin n → Form n ℤ)) hz
  rw [macaulayMatrix,RingHom.map_det,RingHom.mapMatrix_apply,map_matrix,
    specialize_forms (powers_hom d),matrix_powers,det_one,map_zero] at h
  exact one_ne_zero h

variable {P : CoefRing d}

/-- Cancel the correction polynomial at the matching weight, without division
in a specialized ring. -/
theorem quotient_homogeneous (hd : ∀ i, 0 < d i)
    (hP : (macaulayMatrix d (genericForm d)).det = (macaulayMinor d (genericForm d)).det * P)
    (i : Fin n) : P.IsWeightedHomogeneous (familyWeight d i) (∏ j ∈ univ.erase i, d j) := by
  have H := degree_principal d i id
  rw [submatrix_id_id,hP] at H
  simp only [id_eq,block_size_add hd] at H
  have h := H.weightedHomogeneousComponent_same
  have hminor : (macaulayMinor d (genericForm d)).det.IsWeightedHomogeneous (familyWeight d i)
      (∑ t : {s : Rows d // nonreduced s}, if first 1 t.val = i then 1 else 0) :=
    degree_principal d i (fun t : {s : Rows d // nonreduced s} => t.val)
  rw [degree_product_component hminor] at h
  have hn := left_ne_zero_of_mul (hP ▸ degree_numerator_ne d)
  have he := mul_left_cancel₀ hn h
  exact he ▸ weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- Degree in the entire coefficient block of the i-th equation. -/
theorem quotient_multidegree (hd : ∀ i, 0 < d i)
    (hP : (macaulayMatrix d (genericForm d)).det = (macaulayMinor d (genericForm d)).det * P)
    (i : Fin n) : P.weightedTotalDegree (familyWeight d i) = ∏ j ∈ univ.erase i, d j := by
  have hn := right_ne_zero_of_mul (hP ▸ degree_numerator_ne d)
  exact WithBot.coe_eq_coe.mp ((weightedTotalDegree_coe _ P hn).symm.trans
    ((quotient_homogeneous hd hP i).weighted_total_degree hn))

theorem homogeneous_scale {R : Type*} [CommRing R] (f : Fin n → Form n R) (i : Fin n) (r : R)
    {m : ℕ} (h : P.IsWeightedHomogeneous (familyWeight d i) m) :
    specialize d (fun j => if j = i then C r * f j else f j) P =
      r ^ m * specialize d f P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero,map_zero,mul_zero]
  | add p q _ _ hp hq => rw [map_add,map_add,hp,hq,mul_add]
  | monomial a b ha =>
    rw [specialize,specialize,eval₂Hom_monomial,eval₂Hom_monomial,mul_left_comm (r ^ m)]
    congr 1
    rw [← ha,Finsupp.weight_apply,Finsupp.sum,← prod_pow_eq_pow_sum,
      Finsupp.prod,Finsupp.prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro s _
    by_cases hs : s.1 = i
    · simp [familyWeight,hs,coeff_C_mul,mul_pow]
    simp [familyWeight,hs]

theorem quotient_scale {R : Type*} [CommRing R] (hd : ∀ i, 0 < d i)
    (hP : (macaulayMatrix d (genericForm d)).det = (macaulayMinor d (genericForm d)).det * P)
    (f : Fin n → Form n R) (i : Fin n) (r : R) :
    specialize d (fun j => if j = i then C r * f j else f j) P =
      r ^ (∏ j ∈ univ.erase i, d j) * specialize d f P :=
  homogeneous_scale f i r (quotient_homogeneous hd hP i)

end AlgebraicLifting.Macaulay
