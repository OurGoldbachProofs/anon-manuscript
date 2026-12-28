import ZariskiCancellationCharZeroDimThree.ZczLLeadingScale
import ZariskiCancellationCharZeroDimThree.ZczLProductRigidity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A ι : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Fintype ι]
variable [IsDomain A] [CharZero A] [WfDvdMonoid A]
variable {D E : Derivation k A A} {F H : ℤ → AddSubgroup A} {e : ℤ}

/-- Product case of the filtered determinant obstruction. All hypotheses
concern ring generators, primality, weight spaces, and the first
derivative. The conclusion excludes an affine-linear orbit of v. -/
theorem chitayat_filtered_obstruction
    {B : Subalgebra k A} {a d : B} {b c p t : A} {u : ι → A}
    (hd : IsLND D) (hp : Prime a) (hnd : ¬ a ∣ d)
    (h : (a : A) * c - b * (d : A) = 1)
    (hS : Algebra.adjoin k ({(a : A), (d : A)} ∪ Set.range u) = B)
    (hg : Algebra.adjoin k ((B : Set A) ∪ {b, c}) = ⊤)
    (hψ : ∏ i, u i = p * t) (hpp : Prime p) (ht : ¬ p ∣ t)
    (hD : ∀ (i : ℤ) (x : A), x ∈ F i → D x ∈ F (i + e))
    (hE : ∀ (i : ℤ) (x : A), x ∈ H i → E x ∈ H (i + e))
    (hl : ∀ (i : ℤ) (x : A), x ∈ H i → D x - E x ∈ F (i - 1 + e))
    (hs : ∀ (i : ℤ) (x : A), x ∈ H i → x ∈ F (i - 1) → x = 0)
    (hf : ∀ i j : ℤ, i ≤ j → H i ≤ F j)
    (hm : ∀ (i j : ℤ) (x y : A), x ∈ H i → y ∈ H j → x * y ∈ H (i + j))
    (hgen : Algebra.adjoin k {x : A | ∃ i, x ∈ H i} = ⊤)
    {j : ℤ} {z : A} (hz : z ∈ H j) (hsharp : D z ∉ F (j - 1 + e))
    {w : ℤ} (hw : 0 < w) (ha₀ : (a : A) ∈ H 0) (hb₀ : b ∈ H (-3 * w))
    (hd₀ : (d : A) ∈ H (3 * w)) (hψ₀ : (∏ i, u i) ∈ H (2 * w))
    (τ : ℕ → A →ₐ[k] A)
    (hτF : ∀ (i : ℕ) (j : ℤ) (x : A), x ∈ F j → τ i x ∈ F j)
    (hτH : ∀ (i : ℕ) (j : ℤ) (x : A), x ∈ H j → τ i x ∈ H j)
    (ha : ∀ i : ℕ, τ i a = (↑(i + 1) : A) * a)
    (hd' : ∀ i : ℕ, τ i d = (↑(i + 1) : A) * d)
    (hu : ∀ (j : ι) (i : ℕ), τ i (u j) = u j)
    (n : ℕ) (he : ∀ i : ℕ, (↑(i + 1) : A) ^ (n + 1) * τ i (D b) = D b) :
    D (D ((a : A) ^ 3 * b - (a : A) ^ 2 * (∏ i, u i) ^ 3 - (d : A) ^ 2)) ≠ 0 := by
  intro hv
  have hn := leading_norm hD hE hl hs hf hm hw ha₀ hb₀ hd₀ hψ₀ hv
  have he' := fun i => leading_scale hE hl hs (τ i) (hτF i) (hτH i) hb₀ (he i)
  have hnil := leading_isLND hD hE hl hs hgen hd
  exact leading_ne_zero hl hz hsharp (chitayat_product_rigidity hnil hp hnd h hS hg hψ
    hpp ht hn τ ha hd' hu n he')

end ZariskiCancellationCharZeroDimThree
