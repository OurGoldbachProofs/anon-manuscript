module

public import GRHApplications.Mass
public import GRHApplications.Arc
public import GRHApplications.Farey

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

theorem model_mass_nonneg (N : ℕ) (x : ℝ) : 0 ≤ modelMass N x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem model_square_norm (N : ℕ) (x : ℝ) :
    ‖modelSquare N x‖ ≤ modelMass N x := by
  unfold modelSquare modelMass
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_pow _ _).le)

theorem model_le_mass {N r b : ℕ} (x : ℝ) (hr : 1 ≤ r) (hu : r ≤ Nat.sqrt N)
    (hb : b ∈ residues r) : ‖model N r b x‖^2 ≤ modelMass N x := by
  refine le_trans (single_le_sum (f := fun a => ‖model N r a x‖^2)
    (fun _ _ => sq_nonneg _) hb) ?_
  exact single_le_sum (f := fun q => ∑ a ∈ residues q, ‖model N q a x‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨hr,hu⟩)

theorem model_large_denominator {N r b : ℕ} (x : ℝ) (hn : 16 ≤ N)
    (hr : Nat.sqrt N < r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b ∈ residues r) :
    ‖model N r b x‖^2 ≤ 40000 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by
  have hq : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr hn
  have hq' : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast (show 1 ≤ Nat.sqrt N by omega)
  have hq0 : (0:ℝ) < Nat.sqrt N := by linarith
  have hqn : r ≤ N := by
    exact hu.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ Nat.sqrt N)).trans (Nat.sqrt_le N))
  have h1 : 1 ≤ N := by omega
  have hL := log_scale h1
  have hbnd : ‖linearSum N (x - b/r)‖ ≤ 6 * (N:ℝ) := by
    unfold linearSum
    refine (norm_sum_le _ _).trans ?_
    simp only [Ar.norm_phase, sum_const, nsmul_eq_mul, mul_one]
    exact block_card h1
  have hcen := centre_bound (by omega : 1 ≤ r) hqn (mem_filter.mp hb).2
  calc
    _ ≤ (8 * Real.log (3 * (N:ℝ)) / Nat.sqrt N * (6 * (4 * (Nat.sqrt N : ℝ)^2)))^2 := by
      rw [model, norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul (hcen.trans (div_le_div_of_nonneg_left (by positivity)
        hq0 (Nat.cast_le.mpr hr.le))) (hbnd.trans
          (mul_le_mul_of_nonneg_left (Arc.scale h1) (by norm_num))) (norm_nonneg _) (by positivity)
    _ = 36864 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by field_simp; ring
    _ ≤ _ := by gcongr <;> norm_num

private theorem norm_sq_add (z w : ℂ) : ‖z+w‖^2 ≤ 2 * (‖z‖^2 + ‖w‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith only [sq_nonneg (‖z‖ - ‖w‖)]

/-- Charge the off-centre remainder once by spacing, once by its actual mass. -/
theorem comparison_inequality {S M A : ℂ} {B E R : ℝ}
    (hm : ‖M‖^2 ≤ B) (ha : ‖A‖ ≤ B) (he : ‖S-M‖^2 ≤ E)
    (hr : ‖A - M^2‖ ≤ R) :
    ‖A - S^2‖^2 ≤ 4 * (R + E) * (‖S‖^2 + B) := by
  have hR := (norm_nonneg _).trans hr
  have hE := (sq_nonneg _).trans he
  have h1 : ‖A - M^2‖^2 ≤ R * (2 * (‖S‖^2 + B)) := by
    rw [sq]
    apply mul_le_mul hr _ (norm_nonneg _) hR
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    linarith only [ha, hm, sq_nonneg ‖S‖]
  have h2 : ‖M^2 - S^2‖^2 ≤ E * (2 * (‖S‖^2 + B)) := by
    rw [norm_sub_rev, sq_sub_sq, norm_mul, mul_pow, mul_comm]
    exact mul_le_mul he ((norm_sq_add S M).trans (by linarith only [hm])) (sq_nonneg _) hE
  rw [show A - S^2 = A - M^2 + (M^2 - S^2) by ring]
  exact (norm_sq_add _ _).trans (by linarith only [h1, h2])

/-- Dirichlet approximation is used pointwise. No measurable choice of
approximating fractions or disjoint partition of the circle is needed. -/
theorem pointwise_comparison (hg : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ x : ℝ,
      ‖discrepancy N x‖^2 ≤
        C * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 * totalMass N x := by
  obtain ⟨D,hD,arc⟩ := arc_estimate hg
  refine ⟨4 * (100000 + 2 * (D + 40000)), by positivity, ?_⟩
  intro N hn x
  let U := (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨r,b,k,hr,hu,hb,hx,ht⟩ := farey_model N hn x
  have he : ‖primeSum N x - model N r b x‖^2 ≤ D * U := by
    simpa only [U, mul_assoc] using arc N hn x r b k hr hu hb hx
  let M := if r ≤ Nat.sqrt N then model N r b x else 0
  have hm : ‖M‖^2 ≤ modelMass N x := by
    unfold M
    split
    · next h => exact model_le_mass x hr h hb
    · simpa using model_mass_nonneg N x
  have hR : ‖modelSquare N x - M^2‖ ≤ 100000 * U := by
    have hid : M^2 = if r ≤ Nat.sqrt N then model N r b x ^ 2 else 0 := by
      unfold M
      split <;> simp
    rw [hid]
    refine ht.trans ?_
    unfold U
    rw [← mul_assoc]
    have h1 := log_scale (show 1 ≤ N by omega)
    gcongr
    norm_num
  have hE : ‖primeSum N x - M‖^2 ≤ 2 * (D + 40000) * U := by
    unfold M
    split
    · exact he.trans (mul_le_mul_of_nonneg_right (by linarith) hU)
    · next h =>
      have hx' : ‖model N r b x‖^2 ≤ 40000 * U := by
        simpa only [U, mul_assoc] using model_large_denominator x hn (lt_of_not_ge h) hu hb
      rw [sub_zero]
      have hsum := norm_sq_add (primeSum N x - model N r b x) (model N r b x)
      rw [sub_add_cancel] at hsum
      linarith only [he, hx', hsum]
  refine (comparison_inequality hm (model_square_norm N x) hE hR).trans_eq ?_
  unfold U totalMass
  ring

end
end GRHApplications
