import HassePolynomialMethod.FlatSections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {K : Type*} [Field K]

theorem times_variable (m : ℕ) (g P : K[X]) :
    J (m+1) g (P * X) = X * J (m+1) g P + g * J m g P := by
  induction m with
  | zero => simp [J,mul_comm]
  | succ m ih =>
    have h : hasseDeriv (m+1) (P*X) = hasseDeriv m P + X * hasseDeriv (m+1) P := by
      rw [← germ_coeff,germ_mul,show germ (X : K[X]) = X + C X by rw [germ,Polynomial.map_X,taylor_X],mul_comm,add_mul,
        coeff_add,coeff_X_mul,coeff_C_mul,germ_coeff,germ_coeff]
    have hs : J (m+1+1) g P = J (m+1) g P + g ^ (m+1) * hasseDeriv (m+1) P := by
      rw [J,sum_range_succ]; rfl
    rw [J,sum_range_succ,← J,ih,h,hs]
    have he : J (m+1) g P = J m g P + g ^ m * hasseDeriv m P := by
      rw [J,sum_range_succ]; rfl
    rw [he,pow_succ]
    ring

theorem finite_defect (m : ℕ) {g : K[X]} (hg : g ≠ 0) :
    ∃ j < m+1, J (m+1) g (g * X^j) ≠ 0 := by
  induction m with
  | zero => exact ⟨0,Nat.one_pos,by simpa [J] using hg⟩
  | succ m ih =>
    obtain ⟨j,hj,hn⟩ := ih
    by_cases h : J (m+1+1) g (g * X^j) = 0
    · refine ⟨j+1,by omega,?_⟩
      rw [pow_succ,← mul_assoc,times_variable,h,mul_zero,zero_add]
      exact mul_ne_zero hg hn
    · exact ⟨j,by omega,h⟩

theorem exact_ceiling (m : ℕ) (S : Finset K) :
    ∃ j ≤ m, (∀ P : K[X], P.natDegree < S.card + j →
      (J (m+1) (nodePoly S) P = 0 ↔ ∀ a ∈ S, P.eval a = 0)) ∧
      ∃ Q : K[X], Q.natDegree = S.card + j ∧ (∀ a ∈ S, Q.eval a = 0) ∧
        J (m+1) (nodePoly S) Q ≠ 0 := by
  classical
  have mon : (nodePoly S).Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have h := finite_defect m mon.ne_zero
  let j := Nat.find h
  have he := Nat.find_spec h
  refine ⟨j,Nat.le_of_lt_succ he.1,(raw_table (Nat.succ_pos m)).mpr ?_,
    nodePoly S * X ^ j,?_,(node_test (apart_field S) _).mp (dvd_mul_right _ _),he.2⟩
  · intro i hi
    by_contra hn
    exact Nat.find_min h hi ⟨lt_trans hi he.1,hn⟩
  · rw [mon.natDegree_mul (monic_X_pow _),node_degree,natDegree_X_pow]
theorem low_digit {g A B : K[X]} (hd : A.natDegree < g.natDegree)
    (h : A + g * B = 0) : A = 0 ∧ B = 0 := by
  have ha : A = 0 := by
    by_contra ne
    have hv : g ∣ A := ⟨-B,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h⟩
    exact (not_le_of_gt hd) (natDegree_le_of_dvd hv ne)
  have hg : g ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hd; omega
  rw [ha,zero_add] at h
  exact ⟨ha,(mul_eq_zero.mp h).resolve_left hg⟩

theorem zero_digits {g : K[X]} (n : ℕ) (f : ℕ → K[X])
    (hd : ∀ j, (f j).natDegree < g.natDegree)
    (h : (∑ j ∈ range n, g ^ j * f j) = 0) : ∀ j < n, f j = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : f 0 + g * (∑ i ∈ range n, g ^ i * f (i+1)) = 0 := by
      rw [sum_range_succ'] at h
      simpa only [mul_sum,pow_succ',pow_zero,one_mul,mul_assoc,add_comm] using h
    have e := low_digit (hd 0) he
    rintro (_|i) hi
    · exact e.1
    · exact ih (fun j => f (j+1)) (fun j => hd (j+1)) e.2 i (Nat.lt_of_succ_lt_succ hi)

/-- A monic grid either gains the whole window or fails at its first grid multiple. -/
theorem window_dichotomy (g : K[X]) (hs : 0 < g.natDegree) (n : ℕ) :
    J (n+2) g g = 0 ↔ Straight g (n+2) := by
  have hg : g ≠ 0 := by intro hz; simp [hz] at hs
  constructor
  · intro h
    let R := ∑ j ∈ range n, g ^ j * hasseDeriv (j+2) g
    have hh : g * (1 + hasseDeriv 1 g + g * R) = 0 := by
      rw [J,sum_range_succ',sum_range_succ'] at h
      have e : (∑ i ∈ range n, g ^ (i+1+1) * hasseDeriv (i+1+1) g) = g * (g * R) := by
        unfold R
        simp only [mul_sum,pow_succ',mul_assoc]
      rw [e,pow_zero,one_mul,hasseDeriv_zero',pow_one] at h
      rw [← h]
      ring
    have hd : (1 + hasseDeriv 1 g).natDegree < g.natDegree := by
      refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
      rw [natDegree_one]
      exact max_lt hs ((natDegree_hasseDeriv_le _ _).trans_lt (by omega))
    obtain ⟨he,hr⟩ := low_digit hd ((mul_eq_zero.mp hh).resolve_left hg)
    have hx := zero_digits (g := g) n (fun i => hasseDeriv (i+2) g)
      (fun i => (natDegree_hasseDeriv_le _ _).trans_lt (by omega)) hr
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_sub,germ_coeff,coeff_sub]
    rcases j with _|_|j
    · simp
    · simpa [add_comm] using he
    · simp [hx j (by omega),coeff_X]
  · intro h
    have he := telescope (k := n+1) h (1 : K[X])
    rwa [mul_one,hasseDeriv_apply_one _ (by omega),mul_zero] at he

end HassePolynomialMethod
