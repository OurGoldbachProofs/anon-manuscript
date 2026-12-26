import HigherDimDynamics.ProductVojtaPN
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimDynamics.BakerIteratePN

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem permLoss (σ : Equiv.Perm ι) (rows low : Finset ι) :
    rows.card - low.card ≤ (Finset.univ.filter (fun i => σ i ∈ rows ∧ i ∉ low)).card := by
  let s := Finset.univ.filter fun i => σ i ∈ rows ∧ i ∉ low
  have sub : rows ⊆ s.image σ ∪ low.image σ := by
    intro i hi
    have h : σ (σ.symm i) = i := σ.apply_symm_apply i
    by_cases ht : σ.symm i ∈ low
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ht,h⟩)
    · have hm : σ.symm i ∈ s := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by rw [h]; exact ⟨hi,ht⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hm,h⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hu := Nat.add_le_add (Finset.card_image_le (s := s) (f := σ))
    (Finset.card_image_le (s := low) (f := σ))
  exact Nat.sub_le_iff_le_add.mpr (h.trans hu)

/-- Local hyperplane contact. Columns in the high filtration vanish
to order at least t on the hyperplane, at every marked row. -/
theorem detPower (M : Matrix ι ι R) (rows low : Finset ι) (π : R) (t : ℕ)
    (entry : ∀ i ∈ rows, ∀ j ∉ low, π^t ∣ M i j) :
    π^((rows.card-low.card)*t) ∣ M.det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let s := Finset.univ.filter fun i => σ i ∈ rows ∧ i ∉ low
  have h := pow_dvd_pow π (Nat.mul_le_mul_right t (permLoss σ rows low))
  apply dvd_trans h
  change π^(s.card*t) ∣ _
  rw [pow_mul', ← Finset.prod_const]
  have hl : (∏ _i ∈ s, π^t) ∣ ∏ i ∈ s, M (σ i) i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    obtain ⟨hr,hc⟩ := (Finset.mem_filter.mp hi).2
    exact entry _ hr _ hc
  exact hl.trans (Finset.prod_dvd_prod_of_subset s Finset.univ (fun i => M (σ i) i) s.subset_univ)

theorem denseDet (M : Matrix ι ι R) (rows low : Finset ι) (π : R) (t c L : ℕ)
    (entry : ∀ i ∈ rows, ∀ j ∉ low, π^t ∣ M i j)
    (pop : L ≤ c*rows.card) (rank : 2*low.card ≤ rows.card) :
    π^(L*t) ∣ M.det^(2*c) := by
  have h := pow_dvd_pow π (ProductVojtaPN.denseThreshold pop rank (t := t))
  rw [pow_mul' π (2*c)] at h
  exact h.trans (pow_dvd_pow_of_dvd (detPower M rows low π t entry) _)

#print axioms permLoss
#print axioms detPower
#print axioms denseDet
end HigherDimDynamics.BakerIteratePN
