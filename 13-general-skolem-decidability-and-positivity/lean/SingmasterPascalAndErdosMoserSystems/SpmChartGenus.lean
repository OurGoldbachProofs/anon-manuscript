module

public import SingmasterPascalAndErdosMoserSystems.SpmLaurent
public import SingmasterPascalAndErdosMoserSystems.SpmBranch
public import SingmasterPascalAndErdosMoserSystems.SpmCubicCritical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

/-- Rank of the first Cech group of the two-chart algebra, by
fibre degree j. The two lattices have cutoffs 0 and -ceil(j*l/k). -/
noncomputable def chartGenus (k l : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k,
    Module.finrank ℂ ((ℤ →₀ ℂ) ⧸ chartBoundaries ((j*l + k-1)/k))

def nonsingular (k l : ℕ) : Prop :=
  ∀ x y : ℂ, curveEq k l x y → (descPochhammer ℂ k).derivative.eval x = 0 →
    (descPochhammer ℂ l).derivative.eval y ≠ 0

theorem quadratic_smooth {l : ℕ} (hl : 3 ≤ l) : nonsingular 2 l := by
  intro x y h hx hy
  have e : 2*x-1 = 0 := by
    norm_num [descPochhammer_succ_right, Polynomial.derivative_mul] at hx
    linear_combination hx
  have b := (double_cover l x y).mp h
  rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero] at b
  have d := branch_simple hl y b
  simp [branchPoly, Polynomial.derivative_mul, hy] at d

theorem double_genus {l : ℕ} (hl : 3 ≤ l) :
    nonsingular 2 l ∧ chartGenus 2 l = (l - 1)/2 := by
  refine ⟨quadratic_smooth hl, ?_⟩
  simp [chartGenus, Finset.sum_range_succ, chart_dimension]
  omega

theorem triple_genus {l : ℕ} (hl : 4 ≤ l) :
    nonsingular 3 l ∧ chartGenus 3 l = (l-1)/3 + (2*l-1)/3 := by
  refine ⟨fun _ _ h => cubic_smooth hl h, ?_⟩
  simp [chartGenus, Finset.sum_range_succ, chart_dimension]
  have h : (2*l+2)/3 = (2*l-1)/3 + 1 := by
    rw [← Nat.add_div_right _ (by decide : 0 < 3), show 2*l-1+3 = 2*l+2 by omega]
  have g : (l+2)/3 = (l-1)/3 + 1 := by
    rw [← Nat.add_div_right _ (by decide : 0 < 3), show l-1+3 = l+2 by omega]
  omega

theorem genus_one_test {k l : ℕ} (hk : 2 ≤ k) (hu : k ≤ 3) (hl : k < l) :
    nonsingular k l ∧ (chartGenus k l = 1 ↔ k = 2 ∧ l ≤ 4) ∧
    (2 ≤ chartGenus k l ↔ 3 ≤ k ∨ 5 ≤ l) := by
  rcases show k = 2 ∨ k = 3 by omega with rfl | rfl
  · obtain ⟨h,d⟩ := double_genus hl
    exact ⟨h, by omega, by omega⟩
  · obtain ⟨h,d⟩ := triple_genus hl
    exact ⟨h, by omega, by omega⟩

end Spm
