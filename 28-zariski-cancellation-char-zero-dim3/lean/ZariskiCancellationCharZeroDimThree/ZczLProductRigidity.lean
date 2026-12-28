import ZariskiCancellationCharZeroDimThree.ZczLWeights
import ZariskiCancellationCharZeroDimThree.ZczLOrbit
import ZariskiCancellationCharZeroDimThree.ZczLOddFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Fintype ι]
variable [IsDomain A] [CharZero A] {D : Derivation k A A}

/-- Product specialization of the third condition on the parameter
polynomial. Every factor, not just the product, is fixed. -/
theorem lnd_fixed_product {u : ι → A} (hD : IsLND D) (hn : ∏ i, u i ≠ 0)
    (hf : D (∏ i, u i) = 0) (i : ι) : D (u i) = 0 := by
  classical
  rw [← Finset.mul_prod_erase _ u (Finset.mem_univ i)] at hn hf
  exact (lnd_factorially_closed hD hn hf).1

variable [CharZero k]

/-- The determinant obstruction after taking the highest component in
Chitayat's second grading, specialized to a product of parameters.
The first two entries have weight one, each parameter has weight zero.
The equation on D b encodes degree -n on a generator of weight -1. -/
theorem chitayat_product_rigidity [WfDvdMonoid A] {B : Subalgebra k A}
    {a d : B} {b c p t : A} {u : ι → A}
    (hD : IsLND D) (hp : Prime a) (hnd : ¬ a ∣ d)
    (h : (a : A) * c - b * (d : A) = 1)
    (hS : Algebra.adjoin k ({(a : A), (d : A)} ∪ Set.range u) = B)
    (hg : Algebra.adjoin k ((B : Set A) ∪ {b, c}) = ⊤)
    (hψ : ∏ i, u i = p * t) (hpp : Prime p) (ht : ¬ p ∣ t)
    (hN : D (D ((d : A) ^ 2 + (a : A) ^ 2 * (∏ i, u i) ^ 3)) = 0)
    (τ : ℕ → A →ₐ[k] A)
    (ha : ∀ i : ℕ, τ i a = (↑(i + 1) : A) * a)
    (hd : ∀ i : ℕ, τ i d = (↑(i + 1) : A) * d)
    (hu : ∀ (j : ι) (i : ℕ), τ i (u j) = u j)
    (n : ℕ) (he : ∀ i : ℕ, (↑(i + 1) : A) ^ (n + 1) * τ i (D b) = D b) :
    D = 0 := by
  have ha0 : (a : A) ≠ 0 := fun h0 => hp.ne_zero (Subtype.ext h0)
  have hd0 : (d : A) ≠ 0 := fun h0 => hnd ((Subtype.ext h0 : d = 0) ▸ dvd_zero _)
  have hn : ∏ i, u i ≠ 0 := hψ ▸ mul_ne_zero hpp.ne_zero (fun h0 => ht (h0 ▸ dvd_zero _))
  obtain ⟨hfa, hfd, hfψ⟩ := lnd_norm_rigidity hD ha0 hd0
    (simple_prime_cube_anisotropic hpp ht hψ) hN
  have hB : B ≤ lndKer D := by
    rw [← hS]
    apply Algebra.adjoin_le
    apply Set.union_subset (Set.pair_subset_iff.mpr ⟨hfa, hfd⟩)
    rintro _ ⟨i, rfl⟩
    exact lnd_fixed_product hD hn hfψ i
  apply determinant_nonpositive hD hB hp hnd h hg hS τ _ n he
  intro y hy
  rcases hy with hy | ⟨j, rfl⟩
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨1, fun i => by rw [pow_one, ha]⟩
    · exact ⟨1, fun i => by rw [pow_one, hd]⟩
  · exact ⟨0, fun i => by rw [pow_zero, one_mul, hu]⟩

end ZariskiCancellationCharZeroDimThree
