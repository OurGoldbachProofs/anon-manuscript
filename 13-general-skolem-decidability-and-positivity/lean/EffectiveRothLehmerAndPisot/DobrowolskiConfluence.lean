module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot
noncomputable section
open Polynomial Finset Matrix Real

variable {n : ℕ}

def dobJet (a : ℂ) (k : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  (lcoeff ℂ k).comp (taylor a)

def dobRank (x : Fin n → ℂ) (i : Fin n) :=
  ((Iio i).filter fun j => x j = x i).card

def dobMatrix (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => dobJet (x i) (dobRank x i) (X ^ j.val)

lemma dob_basis (x : Fin n → ℂ) (p : Fin n → ℂ[X]) (hd : ∀ i, (p i).natDegree = i.val)
    (hm : ∀ i, (p i).Monic) :
    (dobMatrix x).det = (Matrix.of fun i j => dobJet (x i) (dobRank x i) (p j)).det := by
  rw [← mul_one (dobMatrix x).det, ← Matrix.det_matrixOfPolynomials p hd hm, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  have hp : p j = ∑ k : Fin n, (p j).coeff k.val • (X : ℂ[X]) ^ k.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (p j).coeff k • (X : ℂ[X]) ^ k)]
    simp_rw [smul_eq_C_mul]
    exact (p j).as_sum_range_C_mul_X_pow' (by rw [hd]; exact j.isLt)
  conv_rhs => rw [hp, map_sum]
  simp only [dobMatrix, Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]

lemma dob_split (x : Fin n → ℂ) (i j : Fin n) :
    dobJet (x i) (dobRank x i) (∏ a ∈ Iio j, (X - C (x a))) =
      if ((Iio j).filter fun a => x a = x i).card ≤ dobRank x i then
        (taylor (x i) (∏ a ∈ Iio j with ¬ x a = x i, (X - C (x a)))).coeff
          (dobRank x i - ((Iio j).filter fun a => x a = x i).card)
      else 0 := by
  change (taylor _ _).coeff _ = _
  rw [← prod_filter_mul_prod_filter_not (Iio j) (fun a => x a = x i), taylor_mul]
  have h : (∏ a ∈ Iio j with x a = x i, (X - C (x a))) =
      (X - C (x i)) ^ ((Iio j).filter fun a => x a = x i).card := by
    rw [← prod_const]
    exact prod_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])
  rw [h, taylor_pow, taylor_X_sub_C, coeff_X_pow_mul']

theorem dob_confluent (x : Fin n → ℂ) :
    (dobMatrix x).det = ∏ i, ∏ j ∈ Iio i with x j ≠ x i, (x i - x j) := by
  let p := fun i : Fin n => ∏ j ∈ Iio i, (X - C (x j))
  have hd : ∀ i, (p i).natDegree = i.val := by
    intro i
    dsimp [p]
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))]
    simp
  rw [dob_basis x p hd (fun i => monic_prod_X_sub_C x (Iio i)), Matrix.det_of_isLowerTriangular]
  · refine prod_congr rfl (fun i _ => ?_)
    rw [Matrix.of_apply, show p i = _ from rfl, dob_split]
    simp [dobRank, eval_prod]
  · intro i j hij
    change i < j at hij
    rw [Matrix.of_apply, show p j = _ from rfl, dob_split, ite_eq_right_iff]
    intro h
    exfalso
    refine (not_lt_of_ge h) (card_lt_card ?_)
    constructor
    · intro l hl
      simp only [mem_filter, mem_Iio] at hl ⊢
      exact ⟨lt_trans hl.1 hij, hl.2⟩
    · intro h'
      have := h' (show i ∈ (Iio j).filter (fun a => x a = x i) from by simp [hij])
      simp at this

lemma dob_det_ne (x : Fin n → ℂ) : (dobMatrix x).det ≠ 0 := by
  rw [dob_confluent]
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (mem_filter.mp hj).2.symm

lemma dob_det_log (x : Fin n → ℂ) :
    ∑ i, ∑ j, log ‖x i - x j‖ = 2 * log ‖(dobMatrix x).det‖ := by
  have h : log ‖(dobMatrix x).det‖ = ∑ i, ∑ j, if j < i then log ‖x i - x j‖ else 0 := by
    rw [dob_confluent, norm_prod, Real.log_prod]
    · refine sum_congr rfl fun i _ => ?_
      rw [norm_prod, Real.log_prod, sum_filter, show Iio i = univ.filter (· < i) by ext; simp,
        sum_filter]
      · refine sum_congr rfl fun j _ => ?_
        by_cases he : x j = x i <;> simp [he]
      · exact fun j hj => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mem_filter.mp hj).2.symm)
    · exact fun i _ => norm_ne_zero_iff.mpr (prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (mem_filter.mp hj).2.symm)
  rw [h, two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h'|h'|h'
  · simp [h', not_lt.mpr h'.le, norm_sub_rev (x j)]
  · simp [h']
  · simp [h', not_lt.mpr h'.le]

lemma dob_entry (x : Fin n → ℂ) (i j : Fin n) :
    ‖dobMatrix x i j‖ ≤ (n : ℝ) ^ dobRank x i * max 1 ‖x i‖ ^ n := by
  change ‖(taylor (x i) (X ^ j.val)).coeff (dobRank x i)‖ ≤ _
  rw [taylor_coeff, X_pow_eq_monomial, hasseDeriv_monomial, eval_monomial, mul_one, norm_mul,
    norm_pow, Complex.norm_natCast]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact_mod_cast (Nat.choose_le_pow j.val (dobRank x i)).trans
      (Nat.pow_le_pow_left j.isLt.le _)
  · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (le_trans (Nat.sub_le _ _) j.isLt.le))

lemma dob_det_upper (x : Fin n → ℂ) :
    ‖(dobMatrix x).det‖ ≤ (n : ℝ)^n * ∏ i, (n : ℝ) ^ dobRank x i * max 1 ‖x i‖ ^ n := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have h : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ (n : ℝ) ^ n := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.factorial_le_pow n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum (fun σ _ => ?_)
  rw [norm_units_zsmul, norm_prod, ← (Equiv.prod_comp σ fun i => (n : ℝ) ^ dobRank x i *
    max 1 ‖x i‖ ^ n)]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => dob_entry x (σ i) i

theorem dob_energy {I : Type*} [Fintype I] [Nonempty I] (x : I → ℂ) (r : I → ℕ)
    (hr : ∀ i, (univ.filter fun j => x j = x i).card ≤ r i) :
    ∑ i, ∑ j, log ‖x i - x j‖ ≤ 2 * ((Fintype.card I + (∑ i, (r i : ℝ))) *
      log (Fintype.card I) + Fintype.card I * ∑ i, log (max 1 ‖x i‖)) := by
  let m := Fintype.card I
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  let e := (Fintype.equivFin I).symm
  let z := x ∘ e
  have h : ∑ i, (dobRank z i : ℝ) ≤ ∑ i, (r i : ℝ) := by
    rw [← e.sum_comp (fun i => (r i : ℝ))]
    refine sum_le_sum (fun i _ => ?_)
    have hh : dobRank z i ≤ r (e i) := by
      refine le_trans ?_ (hr (e i))
      exact card_le_card_of_injOn e
        (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
        e.injective.injOn
    exact_mod_cast hh
  rw [← e.sum_comp (fun i => ∑ j, log ‖x i - x j‖)]
  simp_rw [← e.sum_comp (fun j => log ‖x (e _) - x j‖)]
  rw [← e.sum_comp (fun i => log (max 1 ‖x i‖))]
  change (∑ i, ∑ j, log ‖z i - z j‖) ≤ 2 * (((m : ℝ) + _) * log m + m * ∑ i, log (max 1 ‖z i‖))
  rw [dob_det_log]
  refine mul_le_mul_of_nonneg_left ((Real.log_le_log (norm_pos_iff.mpr (dob_det_ne z))
    (dob_det_upper z)).trans ?_) (by norm_num)
  have hp : 0 < (m : ℝ) := by linarith
  change log ((m : ℝ)^m * ∏ i, (m : ℝ) ^ dobRank z i * max 1 ‖z i‖ ^ m) ≤ _
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_prod (by intros; positivity)]
  have hl (i : Fin m) : log ((m : ℝ) ^ dobRank z i * max 1 ‖z i‖ ^ m) =
      dobRank z i * log m + m * log (max 1 ‖z i‖) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  simp_rw [hl]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, add_mul, ← add_assoc]
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right h (Real.log_nonneg hm)) _) _

#print axioms dob_basis
#print axioms dob_split
#print axioms dob_confluent
#print axioms dob_det_ne
#print axioms dob_det_log
#print axioms dob_entry
#print axioms dob_det_upper
#print axioms dob_energy

end
end EffectiveRothLehmerAndPisot
