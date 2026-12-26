import TwistCompatibility.Genus2.PadicGeneral.Points

noncomputable section
namespace TwistCompatibility.Genus2.PadicGeneral.Mumford

open Polynomial
variable {K : Type*} [Field K] {r : Fin 5 → K} {d : K} {u v w : K[X]}

def polynomial (r : Fin 5 → K) (d : K) : K[X] := C d * ∏ i, (X - C (r i))

/-- The product of the four other root differences. -/
def gap (r : Fin 5 → K) (i : Fin 5) := ∏ j ∈ Finset.univ.erase i, (r i - r j)

theorem gap_ne (hr : Function.Injective r) (i : Fin 5) : gap r i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (hr.ne (Finset.mem_erase.mp hj).1.symm)

theorem at_branch (r : Fin 5 → K) (d : K) (i : Fin 5) :
    eval (r i) (polynomial r d) = 0 ∧ eval (r i) (derivative (polynomial r d)) = d * gap r i := by
  rw [polynomial,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,eval_sub,eval_C,
    eval_X,eval_mul,eval_add,sub_self,zero_mul,add_zero,zero_add,
    sub_zero,one_mul,mul_zero,eval_prod,gap,and_self]

theorem is_root_of_dvd {a : K} (ha : eval a u = 0) (h : u ∣ v ^ 2 - polynomial r d) :
    eval a v ^ 2 = eval a (polynomial r d) := by
  obtain ⟨w,hw⟩ := h
  have H := congrArg (eval a) hw
  rwa [eval_sub,eval_pow,eval_mul,ha,zero_mul,sub_eq_zero] at H

theorem simple_branch (hr : Function.Injective r) (hd : d ≠ 0)
    (h : u ∣ v ^ 2 - polynomial r d) (i : Fin 5) (hi : eval (r i) u = 0) :
    eval (r i) (derivative u) ≠ 0 := by
  have ht := is_root_of_dvd hi h
  rw [(at_branch r d i).1,sq_eq_zero_iff] at ht
  obtain ⟨w,hw⟩ := h
  have H := congrArg (fun g => eval (r i) (derivative g)) hw
  intro he
  simp only [pow_two,derivative_sub,derivative_mul,eval_sub,eval_add,eval_mul,
    hi,he,ht,zero_mul,mul_zero,zero_add,(at_branch r d i).2,zero_sub,neg_eq_zero] at H
  exact mul_ne_zero hd (gap_ne hr i) H

theorem monic_resultant_extend (hu : u.Monic) (v : K[X]) {n : ℕ} (hv : v.natDegree ≤ n) :
    u.resultant v u.natDegree n = u.resultant v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,hu.coeff_natDegree,one_pow,one_mul]

theorem monic_resultant_congr (hu : u.Monic) (h : u ∣ v - w) :
    u.resultant v = u.resultant w := by
  obtain ⟨t,ht⟩ := h
  let n := v.natDegree + w.natDegree + (t.natDegree + u.natDegree)
  have hv : v.natDegree ≤ n := by unfold n; omega
  have hw : w.natDegree ≤ n := by unfold n; omega
  rw [← monic_resultant_extend hu _ hv,← monic_resultant_extend hu _ hw]
  have he : v = w + u * t := by rw [← ht,add_sub_cancel]
  rw [he]
  exact resultant_add_mul_right _ _ _ _ _ (by unfold n; omega) le_rfl

theorem square_resultant (hu : u.Monic) (h : u ∣ v ^ 2 - w) :
    u.resultant w = (u.resultant v) ^ 2 := by
  rw [← monic_resultant_congr hu h]
  by_cases hv : v = 0
  · subst v
    simp only [sq,zero_mul,natDegree_zero,resultant_zero_right,pow_zero,mul_one]
    cases u.natDegree <;> simp
  exact resultant_pow_right _ _ _ _ le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hv))

theorem linear_resultant (u : K[X]) (a : K) :
    u.resultant (X - C a) = (-1)^u.natDegree * eval a u := by
  rw [natDegree_X_sub_C, resultant_X_sub_C_right _ _ _ le_rfl]

/-- Twists require the factor d per degree. The sign reverses the root differences. -/
theorem norm_product (hd : d ≠ 0) (hu : u.Monic) (h : u ∣ v ^ 2 - polynomial r d) :
    (∏ i, ((-d) ^ u.natDegree * eval (r i) u)) = ((d ^ u.natDegree)^2 * u.resultant v)^2 := by
  have ht : (∏ i, (X - C (r i)).leadingCoeff) ≠ 0 := by simp
  have he := square_resultant hu h
  rw [polynomial,natDegree_C_mul hd,resultant_C_mul_right,
    resultant_prod_right _ _ _ _ le_rfl ht] at he
  simp_rw [linear_resultant] at he
  have he' (i : Fin 5) : (-d)^u.natDegree * eval (r i) u =
      d ^ u.natDegree * ((-1) ^ u.natDegree * eval (r i) u) := by
    rw [← mul_assoc,← mul_pow,mul_neg_one]
  simp_rw [he']
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_pow,← he]
  ring

end TwistCompatibility.Genus2.PadicGeneral.Mumford
