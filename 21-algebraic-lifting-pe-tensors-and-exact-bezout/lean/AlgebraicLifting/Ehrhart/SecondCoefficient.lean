import AlgebraicLifting.Ehrhart.FacetCounts

/-! The second coefficient is half of the facet area measured in the
induced lattice.  Reciprocity isolates the boundary polynomial. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume MeasureTheory Polynomial

theorem coefficient_limit {p : ℝ[X]} {m : ℕ} (hd : p.natDegree ≤ m) :
    Tendsto (fun t : ℕ => p.eval (t : ℝ) / (t : ℝ)^m) atTop (𝓝 (p.coeff m)) := by
  by_cases hp : p = 0
  · simp [hp]
  rcases hd.eq_or_lt with he|hl
  · have h' : p.degree = (X ^ m : ℝ[X]).degree := by
      rw [degree_eq_natDegree hp,he,degree_X_pow]
    have hz := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq h').comp tendsto_natCast_atTop_atTop
    rw [← he,coeff_natDegree]
    simpa [Function.comp_def,he] using hz
  have h' : p.degree < (X ^ m : ℝ[X]).degree :=
    degree_lt_degree (by rw [natDegree_X_pow]; exact hl)
  have hz := (div_tendsto_atTop_zero_of_degree_lt h').comp tendsto_natCast_atTop_atTop
  rw [coeff_eq_zero_of_natDegree_lt hl]
  simpa [Function.comp_def] using hz

variable {ι : Type} [Fintype ι]

theorem boundary_polynomial {S : Set (ι → ℝ)} {p : ℝ[X]} (h : IsEhrhart S p)
    (hm : 0 < Fintype.card ι) :
    Tendsto (fun t : ℕ => ((count S t : ℝ) - count (interior S) t) /
      (t : ℝ)^(Fintype.card ι - 1)) atTop (𝓝 (2 * p.coeff (Fintype.card ι - 1))) := by
  obtain ⟨hd,_,_,he,hr⟩ := h
  let q := p - scaleRoots p (-1)
  have hq : q.natDegree ≤ Fintype.card ι - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [show q = _ from rfl,coeff_sub,coeff_scaleRoots,hd,
      Nat.sub_eq_zero_of_le (by omega : Fintype.card ι ≤ k),pow_zero,mul_one,sub_self]
  have hc : q.coeff (Fintype.card ι - 1) = 2 * p.coeff (Fintype.card ι - 1) := by
    rw [show q = _ from rfl,coeff_sub,coeff_scaleRoots,hd,
      show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega,pow_one]
    ring
  rw [← hc]
  apply (coefficient_limit hq).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hs := scaleRoots_eval_mul p (-(t : ℝ)) (-1)
  rw [neg_one_mul,neg_neg,hd,hr t ht,← mul_assoc,← mul_pow] at hs
  simp only [q,eval_sub,he,hs,neg_mul_neg,one_mul,one_pow]

/-- No primitiveness is required of the incident edges.  The denominator
is the covolume of the entire lattice parallel to each facet. -/
theorem Frame.second_coefficient {β : Type} [Fintype β] [Nontrivial β] (F : Frame β ι)
    {p : ℝ[X]} (h : IsEhrhart F.simplex p) :
    p.coeff (Fintype.card ι - 1) = (1 / 2 : ℝ) *
      ∑ i, volume.real (F.facet i) / ZLattice.covolume (F.lattice i) := by
  have hm : 0 < Fintype.card ι := by
    have := F.size
    have : 1 < Fintype.card β := Fintype.one_lt_card
    omega
  have he := tendsto_nhds_unique (boundary_polynomial h hm) F.boundary_limit
  unfold Frame.normalizedArea at he
  rw [← he]
  ring

end AlgebraicLifting.Ehrhart
