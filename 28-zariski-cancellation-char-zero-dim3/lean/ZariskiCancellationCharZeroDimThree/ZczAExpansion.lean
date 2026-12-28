import ZariskiCancellationCharZeroDimThree.ZczADegree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
variable {σ : Type*} {ι : A →ₐ[k] MvPolynomial σ k}

/-- A parameter dividing every element that vanishes at the point gives polynomial
expansions. The total degree of the embedded element bounds the number of divisions. -/
theorem aeh_expansion (hi : Function.Injective ι) (v : A →ₐ[k] k)
    {u : A} (hu : u ≠ 0) (hv : v u = 0) (hdiv : ∀ a : A, v a = 0 → u ∣ a) (a : A) :
    ∃ p : Polynomial k, Polynomial.aeval u p = a ∧ p.natDegree ≤ (ι a).totalDegree := by
  by_cases h : a - algebraMap k A (v a) = 0
  · refine ⟨Polynomial.C (v a), ?_, ?_⟩
    · rw [Polynomial.aeval_C, sub_eq_zero.mp h |>.symm]
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le _
  obtain ⟨b, hb⟩ := hdiv (a - algebraMap k A (v a)) (by
    rw [map_sub, v.commutes, Algebra.algebraMap_self_apply, sub_self])
  have hb0 : b ≠ 0 := by
    intro h0
    exact h (by rw [hb, h0, mul_zero])
  have hlt := aeh_degree_drop hi (aeh_parameter_positive hi v hu hv) hb0 hb
  obtain ⟨q, hq, hn⟩ := aeh_expansion hi v hu hv hdiv b
  refine ⟨Polynomial.X * q + Polynomial.C (v a), ?_, ?_⟩
  · rw [map_add, map_mul, Polynomial.aeval_X, hq, Polynomial.aeval_C, ← hb,
      sub_add_cancel]
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X, add_comm]
      exact Nat.succ_le_of_lt (hn.trans_lt hlt)
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le _
termination_by (ι a).totalDegree

theorem aeh_parameter_surjective (hi : Function.Injective ι) (v : A →ₐ[k] k)
    {u : A} (hu : u ≠ 0) (hv : v u = 0) (hdiv : ∀ a : A, v a = 0 → u ∣ a) :
    Function.Surjective (Polynomial.aeval (R := k) u) := by
  intro a
  obtain ⟨p, hp, _⟩ := aeh_expansion hi v hu hv hdiv a
  exact ⟨p, hp⟩

end ZariskiCancellationCharZeroDimThree
