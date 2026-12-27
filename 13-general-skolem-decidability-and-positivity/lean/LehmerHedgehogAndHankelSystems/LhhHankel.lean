module
public import LehmerHedgehogAndHankelSystems.LhhHankelKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open Finset PowerSeries

variable {K : Type*} [CommRing K]

/-- Rationality as a polynomial identity. The denominator must be nonzero. -/
def IsRational (f : PowerSeries K) : Prop :=
  ∃ Q A : Polynomial K, Q ≠ 0 ∧ (Q : PowerSeries K) * f = (A : PowerSeries K)

lemma hankel_coeff_product (f : PowerSeries K) (Q : Polynomial K) (r i : ℕ)
    (hQ : Q.natDegree ≤ r) :
    coeff (i+r) ((Q : PowerSeries K) * f) =
      hankelMoment f r (fun j => Q.coeff (r-j)) i := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => coeff j (Q : PowerSeries K) * coeff k f)]
  simp only [Polynomial.coeff_coe]
  calc
    _ = ∑ j ∈ range (r+1), Q.coeff j * coeff (i+r-j) f := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range] at hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j), zero_mul]
    _ = _ := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [Nat.add_sub_cancel, show i+r-(r-j) = i+j by omega, mul_comm]

lemma hankel_denominator {f : PowerSeries K} {r : ℕ} {a : ℕ → K}
    (har : a r ≠ 0) (ha : ∀ i, hankelMoment f r a i = 0) :
    ∃ Q A : Polynomial K, Q.coeff 0 ≠ 0 ∧ Q.natDegree ≤ r ∧ A.degree < ↑r ∧
      (Q : PowerSeries K) * f = (A : PowerSeries K) := by
  let Q := trunc (r+1) (PowerSeries.mk (fun j => a (r-j)))
  have hd : Q.natDegree ≤ r := Nat.le_of_lt_succ (natDegree_trunc_lt _ r)
  have he : ∀ i, coeff (i+r) ((Q : PowerSeries K) * f) = 0 := by
    intro i
    rw [hankel_coeff_product f Q r i hd, ← ha i]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have eq : Q.coeff (r-j) = a j := by
      unfold Q
      rw [coeff_trunc, ite_eq_left (by omega), coeff_mk, show r-(r-j) = j by omega]
    exact congrArg (coeff (i+j) f * ·) eq
  let g := (Q : PowerSeries K) * f
  refine ⟨Q, trunc r g, ?_, hd, degree_trunc_lt g r, ?_⟩
  · simpa [Q, coeff_trunc] using har
  · apply PowerSeries.ext
    intro n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split
    · rfl
    · simpa [Nat.sub_add_cancel (by omega : r ≤ n)] using he (n-r)

variable [IsDomain K]

/-- The numerator degree uses the bottom value for zero. This covers r = 0. -/
theorem hankel_of_quotient {f : PowerSeries K} {Q A : Polynomial K} {r N : ℕ}
    (hQ : Q ≠ 0) (he : (Q : PowerSeries K) * f = (A : PowerSeries K))
    (hd : Q.natDegree ≤ r) (ha : A.degree < ↑r) (hr : r ≤ N) :
    (hankel N f).det = 0 := by
  have hdn := hd.trans hr
  apply (hankel_singular_iff N f).mpr
  refine ⟨fun j => Q.coeff (N-j), ⟨N-Q.natDegree,Nat.sub_le _ _,?_⟩, ?_⟩
  · change Q.coeff (N-(N-Q.natDegree)) ≠ 0
    rw [Nat.sub_sub_self hdn, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  · intro i _
    rw [← hankel_coeff_product f Q N i hdn, he, Polynomial.coeff_coe]
    exact (Polynomial.degree_lt_iff_coeff_zero A r).mp ha (i+N) (by omega)

/-- Exact cutoff. For eventual vanishing beginning at index r, one can require a
nonzero constant coefficient while retaining both degree bounds. -/
theorem kronecker_cutoff (f : PowerSeries K) (r : ℕ) :
    (∀ N ≥ r, (hankel N f).det = 0) ↔
      ∃ Q A : Polynomial K, Q.coeff 0 ≠ 0 ∧ Q.natDegree ≤ r ∧ A.degree < ↑r ∧
        (Q : PowerSeries K) * f = (A : PowerSeries K) := by
  classical
  constructor
  · intro h
    have hex : ∃ n, ∀ N ≥ n, (hankel N f).det = 0 := ⟨r,h⟩
    let n := Nat.find hex
    have hn : n ≤ r := Nat.find_min' hex h
    have ht : ∀ N ≥ n, (hankel N f).det = 0 := Nat.find_spec hex
    have hp : ∀ k : ℕ, k+1 = n → (hankel k f).det ≠ 0 := by
      intro k hk hkz
      have hle : n ≤ k := Nat.find_min' hex (by
        intro m hm
        rcases hm.eq_or_lt with he | he
        · exact he ▸ hkz
        · exact ht m (by omega))
      omega
    obtain ⟨a,hne,he⟩ := hankel_recurrence hp ht
    obtain ⟨Q,A,hQ,hd,ha,heq⟩ := hankel_denominator hne he
    exact ⟨Q,A,hQ,hd.trans hn,ha.trans_le (by exact_mod_cast hn),heq⟩
  · rintro ⟨Q,A,hQ,hd,ha,he⟩ N hN
    exact hankel_of_quotient (fun hz => hQ (by rw [hz, Polynomial.coeff_zero])) he hd ha hN

theorem kronecker_iff (f : PowerSeries K) :
    IsRational f ↔ ∃ r : ℕ, ∀ N ≥ r, (hankel N f).det = 0 := by
  constructor
  · rintro ⟨Q,A,hQ,he⟩
    refine ⟨max Q.natDegree (A.natDegree+1), fun _ hN =>
      hankel_of_quotient hQ he (le_max_left _ _) ?_ hN⟩
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self A.natDegree) (le_max_right Q.natDegree _)
  · rintro ⟨r,h⟩
    obtain ⟨Q,A,hQ,_,_,he⟩ := (kronecker_cutoff f r).mp h
    exact ⟨Q,A,fun hz => hQ (by rw [hz, Polynomial.coeff_zero]),he⟩

theorem hankel_nonzero_often {f : PowerSeries K} (h : ¬ IsRational f) (r : ℕ) :
    ∃ N ≥ r, (hankel N f).det ≠ 0 := by
  rw [kronecker_iff] at h
  push Not at h
  exact h r

theorem hankel_polynomial (P : Polynomial K) {N : ℕ} (hN : P.natDegree < N) :
    (hankel N (P : PowerSeries K)).det = 0 := by
  refine hankel_of_quotient (Q := 1) (A := P) (r := N) one_ne_zero (by simp)
    (by simp) (lt_of_le_of_lt Polynomial.degree_le_natDegree ?_) le_rfl
  exact_mod_cast hN

theorem hankel_cyclotomic (m : ℕ) {N : ℕ} (hN : (Polynomial.cyclotomic m K).natDegree < N) :
    (hankel N (Polynomial.cyclotomic m K : PowerSeries K)).det = 0 :=
  hankel_polynomial _ hN

#print axioms hankel_coeff_product
#print axioms hankel_denominator
#print axioms hankel_of_quotient
#print axioms kronecker_cutoff
#print axioms kronecker_iff
#print axioms hankel_nonzero_often
#print axioms hankel_polynomial
#print axioms hankel_cyclotomic

end LehmerHedgehogAndHankelSystems
