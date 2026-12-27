import HassePolynomialMethod.MixedWindows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {K T : Type*} [Field K] {q : ℕ}

/-- Coefficients in the group algebra of a cyclic group. -/
def slice (q b : ℕ) (P : K[X]) : K := (P %ₘ (X ^ q - 1)).coeff b

theorem cyc_monic (K : Type*) [Field K] (hq : 0 < q) : (X ^ q - 1 : K[X]).Monic := by
  simpa using monic_X_pow_sub_C (1 : K) hq.ne'

theorem cyc_degree (K : Type*) [Field K] (q : ℕ) : (X ^ q - 1 : K[X]).natDegree = q := by
  simpa using natDegree_X_pow_sub_C (n := q) (1 : K)

theorem fold_power (hq : 0 < q) (d : ℕ) :
    (X ^ d : K[X]) %ₘ (X ^ q - 1) = X ^ (d % q) := by
  have hd : (X ^ q - 1 : K[X]) ∣ X ^ d - X ^ (d % q) := by
    have h := sub_dvd_pow_sub_pow (X ^ q : K[X]) 1 (d / q)
    rw [one_pow] at h
    have H := dvd_mul_of_dvd_right h (X ^ (d % q))
    rwa [mul_sub,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at H
  rw [modByMonic_eq_of_dvd_sub (cyc_monic K hq) hd]
  apply (modByMonic_eq_self_iff (cyc_monic K hq)).mpr
  apply degree_lt_degree
  rw [natDegree_X_pow,cyc_degree]
  exact Nat.mod_lt d hq

theorem slice_power (hq : 0 < q) (b d : ℕ) :
    slice q b (X ^ d : K[X]) = if d % q = b then 1 else 0 := by
  simp only [slice,fold_power hq,coeff_X_pow,eq_comm (a := b)]

theorem slice_sum (s : Finset T) (P : T → K[X]) (q b : ℕ) :
    slice q b (∑ t ∈ s, P t) = ∑ t ∈ s, slice q b (P t) := by
  simp only [slice,← modByMonicHom_apply,map_sum,finsetSum_coeff]

theorem slice_scale (q b : ℕ) (a : K) (P : K[X]) :
    slice q b (C a * P) = a * slice q b P := by
  rw [slice,← smul_eq_C_mul,smul_modByMonic,← lcoeff_apply,map_smul,smul_eq_mul,lcoeff_apply,slice]

def enumerator (s : Finset T) (w : T → K) (d : T → ℕ) :=
  ∑ t ∈ s, C (w t) * X ^ d t

theorem slice_count (s : Finset T) (w : T → K) (d : T → ℕ) (hq : 0 < q) (b : ℕ) :
    slice q b (enumerator s w d) = ∑ t ∈ s with d t % q = b, w t := by
  rw [enumerator,slice_sum,sum_filter]
  simp only [slice_scale,slice_power hq,mul_ite,mul_one,mul_zero]

theorem all_slices (hq : 0 < q) (P : K[X]) :
    (∀ b < q, slice q b P = 0) ↔ X ^ q - 1 ∣ P := by
  rw [← modByMonic_eq_zero_iff_dvd (cyc_monic K hq)]
  constructor
  · intro hz
    have hn : (X ^ q - 1 : K[X]) ≠ 1 := by
      intro e
      have h := cyc_degree K q
      rw [e,natDegree_one] at h
      omega
    have hd := natDegree_modByMonic_lt P (cyc_monic K hq) hn
    rw [cyc_degree] at hd
    ext b
    rw [coeff_zero]
    by_cases hb : b < q
    · exact hz b hb
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h b _
    rw [slice,h,coeff_zero]

theorem torus_nodes {S : Finset K} (hq : 0 < q) (hS : S.card = q)
    (h : ∀ a ∈ S, a ^ q = 1) : nodePoly S = X ^ q - 1 := by
  apply node_identify (cyc_monic _ hq)
  · rw [cyc_degree,hS]
  · intro a ha
    simp [h a ha]

theorem torus_criterion {S : Finset K} (hq : 0 < q) (hS : S.card = q)
    (h : ∀ a ∈ S, a ^ q = 1) (P : K[X]) :
    (∀ a ∈ S, P.eval a = 0) ↔ ∀ b < q, slice q b P = 0 := by
  rw [all_slices hq,← torus_nodes hq hS h,node_test (apart_field _)]

theorem scaled_monomial (a : K) (j d : ℕ) :
    a ^ j * (hasseDeriv j (X ^ d)).eval a = (d.choose j : K) * a ^ d := by
  rw [← monomial_one_right_eq_X_pow,hasseDeriv_monomial,← C_mul_X_pow_eq_monomial,
    eval_mul,eval_C,eval_X_pow,mul_one,mul_left_comm,← pow_add]
  by_cases h : j ≤ d
  · rw [Nat.add_sub_of_le h]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem scaled_column (s : Finset T) (w : T → K) (d : T → ℕ) (a : K) (j : ℕ) :
    a ^ j * (hasseDeriv j (enumerator s w d)).eval a =
    (enumerator s (fun t => w t * (d t).choose j) d).eval a := by
  unfold enumerator
  simp only [← smul_eq_C_mul,map_sum,map_smul,eval_finsetSum,eval_smul,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_left_comm,scaled_monomial,eval_X_pow,mul_assoc]

/-- All multiplicities by weighted cyclic folds, regardless of total degree. -/
theorem torus_jets {S : Finset K} (hq : 0 < q) (hS : S.card = q)
    (h : ∀ a ∈ S, a ^ q = 1) (s : Finset T) (w : T → K) (d : T → ℕ) (m : ℕ) :
    (nodePoly S)^m ∣ enumerator s w d ↔
    ∀ j < m, ∀ b < q, (∑ t ∈ s with d t % q = b, w t * (d t).choose j) = 0 := by
  rw [node_power,divisor_test (apart_field _)]
  have line (j : ℕ) :
      (∀ b < q, (∑ t ∈ s with d t % q = b, w t * (d t).choose j) = 0) ↔
        ∀ a ∈ S, (hasseDeriv j (enumerator s w d)).eval a = 0 := by
    simp_rw [← slice_count s (fun t => w t * (d t).choose j) d hq]
    rw [← torus_criterion hq hS h]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    have hn : a ≠ 0 := by
      intro hz
      have ht := h a ha
      rw [hz,zero_pow hq.ne'] at ht
      exact zero_ne_one ht
    rw [← scaled_column,mul_eq_zero,or_iff_right (pow_ne_zero _ hn)]
  simp_rw [line]
  exact ⟨fun f j hj a ha => f a ha j hj,fun f a ha j hj => f j hj a ha⟩
end HassePolynomialMethod
