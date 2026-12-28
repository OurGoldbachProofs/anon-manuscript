import ZariskiCancellationCharZeroDimThree.ZczEPolynomial
import ZariskiCancellationCharZeroDimThree.ZczEDerksen
import ZariskiCancellationCharZeroDimThree.ZczEIsomorphism

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree

universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

variable {A : Type (max u v)} [CommRing A] [Algebra k A]

theorem ML_exp_obstruction (σ : Type v) (h : ML_exp k A ≠ ⊥) :
    IsEmpty (A ≃ₐ[k] MvPolynomial σ k) :=
  ⟨fun e => h ((ML_exp_bottom_iff e).mpr (ML_exp_polynomial k σ))⟩

theorem ML_exp_witness (σ : Type v) {x : A} (hn : ∀ c : k, algebraMap k A c ≠ x)
    (hx : ∀ φ : A →ₐ[k] Polynomial A, IsExpMap φ → φ x = Polynomial.C x) :
    IsEmpty (A ≃ₐ[k] MvPolynomial σ k) := by
  apply ML_exp_obstruction
  intro h
  have hm : x ∈ ML_exp k A := (mem_ML_exp x).mpr hx
  rw [h] at hm
  obtain ⟨c, hc⟩ := hm
  exact hn c hc

theorem DK_exp_obstruction [Nontrivial k] (σ : Type v) [Nontrivial σ]
    (h : DK_exp k A ≠ ⊤) : IsEmpty (A ≃ₐ[k] MvPolynomial σ k) :=
  ⟨fun e => h ((DK_exp_top_iff e).mpr (DK_exp_polynomial k σ))⟩

/-- If all nonconstant actions have fixed rings in the same proper subalgebra,
the ambient ring cannot be a polynomial algebra of rank at least two. -/
theorem DK_exp_witness [Nontrivial k] (σ : Type v) [Nontrivial σ]
    (S : Subalgebra k A) {x : A} (hx : x ∉ S)
    (h : ∀ φ : A →ₐ[k] Polynomial A, IsExpMap φ → φ ≠ Polynomial.CAlgHom → expFixed φ ≤ S) :
    IsEmpty (A ≃ₐ[k] MvPolynomial σ k) := by
  have le : DK_exp k A ≤ S := by
    apply Algebra.adjoin_le
    rintro a ⟨φ, hφ, hn, ha⟩
    exact h φ hφ hn ha
  apply DK_exp_obstruction
  intro he
  exact hx (le (by rw [he]; exact Set.mem_univ _))

end ZariskiCancellationCharZeroDimThree
