import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformLangHeight.GramBounds

/-- Squared successive minima, Gram determinant, and squared volume factor
(vol of the Euclidean unit ball divided by 2^r, then squared). -/
def Minkowski {r : ℕ} (μ : Fin r → ℝ) (R v : ℝ) : Prop :=
  v * (∏ i, μ i) ≤ R

theorem uniformMinima {r : ℕ} {μ : Fin r → ℝ} {R v h : ℝ}
    (hm : Minkowski μ R v) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hu : ∀ i, h ≤ μ i) : v*h^r ≤ R := by
  have hprod : ∏ _i : Fin r, h ≤ ∏ i, μ i :=
    Finset.prod_le_prod₀ (fun _ _ => hh) (fun i _ => hu i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact (mul_le_mul_of_nonneg_left hprod hv).trans hm

theorem collectiveMinima {r : ℕ} {μ : Fin r → ℝ} {R v h k : ℝ}
    (hm : Minkowski μ R v) (hv : 0 ≤ v) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hu : ∀ i, h ≤ μ i) (hw : ∃ i, k ≤ μ i) : v*(h^(r-1)*k) ≤ R := by
  obtain ⟨i,hi⟩ := hw
  have he : i ∈ Finset.univ := Finset.mem_univ i
  have hp : ∏ _j ∈ Finset.univ.erase i, h ≤ ∏ j ∈ Finset.univ.erase i, μ j :=
    Finset.prod_le_prod₀ (fun _ _ => hh) (fun j _ => hu j)
  rw [Finset.prod_const, Finset.card_erase_of_mem he, Finset.card_univ, Fintype.card_fin] at hp
  have hp' := mul_le_mul hp hi hk ((show 0 ≤ h^(r-1) by positivity).trans hp)
  rw [Finset.prod_erase_mul _ _ he] at hp'
  exact (mul_le_mul_of_nonneg_left hp' hv).trans hm

/-- The minima can be attained by vectors of a finite-index subgroup.
Only one of the corresponding heights must see the whole variety. -/
theorem atLeastOne {r : ℕ} {μ : Fin r → ℝ} {k : ℝ}
    (h : ¬ ∀ i, μ i < k) : ∃ i, k ≤ μ i := by
  simpa only [not_forall,not_lt] using h

theorem indexGrowth {R v : ℝ} {i : ℕ} (hv : v ≤ R) (hr : 0 ≤ R)
    (hi : 1 ≤ i) : v ≤ (i:ℝ)^2*R := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  exact hv.trans (le_mul_of_one_le_left hr (one_le_pow₀ hi'))

theorem thresholdDirection {R L W C a : ℝ} (hl : L ≤ R) (ha : 0 < a)
    (h : a*C^10 = R) (hs : C < W) (hc : 0 ≤ C) : L < a*W^10 := by
  exact hl.trans_lt (h.symm.trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hs hc (by decide)) ha))

theorem rankTwoWall (c : ℝ) (hc : 0 < c) :
    ∃ H : ℝ, 1 ≤ H ∧ H < c*H^2 := by
  let H := max 1 (1/c+1)
  have h : 1 ≤ H := le_max_left _ _
  have h' : 1/c < H := lt_of_lt_of_le (by linarith : 1/c < 1/c+1) (le_max_right _ _)
  have ht : 1 < H*c := (div_lt_iff₀ hc).mp h'
  refine ⟨H,h,?_⟩
  nlinarith [mul_lt_mul_of_pos_right ht (by linarith : 0 < H)]

end UniformLangHeight.GramBounds

#print axioms UniformLangHeight.GramBounds.uniformMinima
#print axioms UniformLangHeight.GramBounds.collectiveMinima
#print axioms UniformLangHeight.GramBounds.atLeastOne
#print axioms UniformLangHeight.GramBounds.indexGrowth
#print axioms UniformLangHeight.GramBounds.thresholdDirection
#print axioms UniformLangHeight.GramBounds.rankTwoWall
