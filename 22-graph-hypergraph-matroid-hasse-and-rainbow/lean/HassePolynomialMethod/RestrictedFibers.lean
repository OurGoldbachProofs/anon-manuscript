import HassePolynomialMethod.CyclicPeriod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace HassePolynomialMethod
open Polynomial Finset

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

def fiber (w : ∀ i, A i → K) (f : ∀ i, A i → ℕ) (q b : ℕ) : K :=
  ∑ x : ∀ i, A i with (∑ i, f i (x i)) % q = b, ∏ i, w i (x i)

def column (w : ∀ i, A i → K) (f : ∀ i, A i → ℕ) (i : I) :=
  enumerator univ (w i) (f i)

theorem factor_fiber (w : ∀ i, A i → K) (f : ∀ i, A i → ℕ) {q : ℕ} (hq : 0 < q) (b : ℕ) :
    fiber w f q b = slice q b (∏ i, column w f i) := by
  unfold fiber
  rw [← slice_count _ _ _ hq]
  unfold column enumerator
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum,map_prod]

/-- The first surviving jet of each weighted list. -/
def OrderAtOne (P : K[X]) (d : ℕ) : Prop :=
  (∀ j < d, (hasseDeriv j P).eval 1 = 0) ∧ (hasseDeriv d P).eval 1 ≠ 0

omit [DecidableEq I] in
theorem list_factor (w : ∀ i, A i → K) (f : ∀ i, A i → ℕ) (d : I → ℕ)
    (h : ∀ i, OrderAtOne (column w f i) (d i)) :
    ∃ Q : K[X], (∏ i, column w f i) = (X-1) ^ (∑ i, d i) * Q ∧ Q.eval 1 ≠ 0 ∧
      Q.eval 1 = ∏ i, (hasseDeriv (d i) (column w f i)).eval 1 := by
  have hd (i : I) : (X-1) ^ d i ∣ column w f i := by
    simpa using (jet_dvd 1 _ _).mpr (h i).1
  choose Q hQ using hd
  have hlead (i : I) : (Q i).eval 1 = (hasseDeriv (d i) (column w f i)).eval 1 := by
    rw [hQ,leading_jet]
  refine ⟨∏ i, Q i,?_,?_,?_⟩
  · simp_rw [hQ,prod_mul_distrib,prod_pow_eq_pow_sum]
  · rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [hlead]; exact (h i).2
  · rw [eval_prod]
    exact prod_congr rfl fun i _ => hlead i

variable {p e q : ℕ} [Fact p.Prime] [CharP K p]

/-- Simultaneous cancellation, exact periods and the common critical value. -/
theorem restricted_sums (hq : q = p ^ e) (w : ∀ i, A i → K) (f : ∀ i, A i → ℕ)
    (d : I → ℕ) (h : ∀ i, OrderAtOne (column w f i) (d i)) :
    ((∀ b < q, fiber w f q b = 0) ↔ q ≤ ∑ i, d i) ∧
    (∀ a, p^a ≤ q → ((∀ b < q, fiber w f q ((p^a+b)%q) = fiber w f q b) ↔
      q ≤ p^a + ∑ i, d i)) ∧
    ((∑ i, d i)+1 = q → ∀ b < q, fiber w f q b =
      ∏ i, (hasseDeriv (d i) (column w f i)).eval 1) := by
  have hp : 0 < q := hq ▸ pow_pos (Fact.out : Nat.Prime p).pos _
  obtain ⟨Q,hQ,hn,he⟩ := list_factor w f d h
  simp_rw [factor_fiber w f hp,hQ]
  refine ⟨cyclic_boundary hq _ hn,fun a ha => period_threshold hq a ha _ hn,?_⟩
  intro hd b hb
  rw [show (∑ i, d i) = q-1 by omega,edge_slice hq hb,he]

theorem every_residue (hq : q = p ^ e) (w : ∀ i, A i → K) (f : ∀ i, A i → ℕ)
    (d : I → ℕ) (h : ∀ i, OrderAtOne (column w f i) (d i)) (he : (∑ i, d i)+1 = q)
    (b : ℕ) (hb : b < q) :
    ∃ x : ∀ i, A i, (∑ i, f i (x i)) % q = b ∧ ∀ i, w i (x i) ≠ 0 := by
  have hx := (restricted_sums hq w f d h).2.2 he b hb
  have hne : fiber w f q b ≠ 0 := by
    rw [hx]
    exact prod_ne_zero_iff.mpr fun i _ => (h i).2
  by_contra! hn
  apply hne
  apply sum_eq_zero
  intro x hx'
  obtain ⟨i,hi⟩ := hn x (mem_filter.mp hx').2
  exact prod_eq_zero (mem_univ i) hi
end HassePolynomialMethod
