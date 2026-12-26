import AlgebraicLifting.Ehrhart.Assembly

/-! Ehrhart polynomiality and Ehrhart–Macdonald reciprocity for arbitrary
full-dimensional integral convex hulls. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Ehrhart
open Finset Filter Topology
open scoped Pointwise

open MixedVolume Polynomial MeasureTheory

variable {ι : Type} [Fintype ι]

theorem signed_grid (S : Set (ι → ℝ)) {n : ℕ} (hn : 0 < n) :
    count S n = Nat.card ↑(S ∩ (n : ℝ)⁻¹ •
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (n : ℝ) ≠ 0 := by positivity
  let f (x : {x : ι → ℤ // embedZ x ∈ (n : ℝ) • S}) :
      ↑(S ∩ (n : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))) :=
    ⟨(n : ℝ)⁻¹ • embedZ x.val,(Set.mem_smul_set_iff_inv_smul_mem₀ hn' _ _).mp x.property,
      BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun i => ⟨x.val i,by
        change (x.val i : ℝ) = (n : ℝ) * ((n : ℝ)⁻¹ * (x.val i : ℝ))
        rw [mul_inv_cancel_left₀ hn']⟩⟩
  refine Nat.card_eq_of_bijective f ⟨?_,?_⟩
  · intro x y h
    have he := congrArg (fun z => (n : ℝ) • (z.val : ι → ℝ)) h
    change (n : ℝ) • (n : ℝ)⁻¹ • embedZ x.val = (n : ℝ) • (n : ℝ)⁻¹ • embedZ y.val at he
    rw [smul_inv_smul₀ hn',smul_inv_smul₀ hn'] at he
    exact Subtype.ext (funext fun i => Int.cast_injective (α := ℝ) (congrFun he i))
  intro y
  choose x hx using BoxIntegral.unitPartition.mem_smul_span_iff.mp y.property.2
  have he : embedZ x = (n : ℝ) • y.val := funext hx
  refine ⟨⟨x,y.val,y.property.1,he.symm⟩,Subtype.ext ?_⟩
  change (n : ℝ)⁻¹ • embedZ x = y.val
  rw [he,inv_smul_smul₀ hn']

theorem top_coefficient {S : Set (ι → ℝ)} (hc : IsCompact S) (hv : Convex ℝ S)
    (hi : (interior S).Nonempty) {p : ℝ[X]} (hd : p.natDegree ≤ Fintype.card ι)
    (he : ∀ t : ℕ, p.eval (t : ℝ) = count S t) :
    p.natDegree = Fintype.card ι ∧ p.leadingCoeff = volume.real S ∧ p.coeff 0 = 1 := by
  have h₀ : p.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simpa [count_zero (hi.mono interior_subset)] using he 0
  have hp : p ≠ 0 := by intro e; simp [e] at h₀
  have hl : Tendsto (fun n : ℕ => p.eval (n : ℝ) / (n : ℝ) ^ Fintype.card ι)
      atTop (𝓝 (volume.real S)) := by
    apply (tendsto_card_div_pow_atTop_volume S hc.isBounded hc.measurableSet
      (hv.addHaar_frontier volume)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [he,signed_grid _ hn]
  have ht : p.natDegree = Fintype.card ι := by
    apply hd.eq_or_lt.resolve_right
    intro h
    have h' : p.degree < (X ^ Fintype.card ι : ℝ[X]).degree :=
      degree_lt_degree (by rw [natDegree_X_pow]; exact h)
    have hz := (div_tendsto_atTop_zero_of_degree_lt h').comp tendsto_natCast_atTop_atTop
    have hb : 0 < volume.real S := ENNReal.toReal_pos
      (ne_of_gt ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)))
      hc.measure_ne_top
    exact hb.ne' (tendsto_nhds_unique hl (by simpa [Function.comp_def] using hz))
  have h' : p.degree = (X ^ Fintype.card ι : ℝ[X]).degree := by
    rw [degree_eq_natDegree hp,ht,degree_X_pow]
  have hz := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq h').comp tendsto_natCast_atTop_atTop
  exact ⟨ht,tendsto_nhds_unique (by simpa [Function.comp_def] using hz) hl,h₀⟩

/-- The ambient interior is appropriate under the full-dimensionality hypothesis.
The claim includes the closed count at zero and all negative evaluations. -/
def IsEhrhart (S : Set (ι → ℝ)) (p : ℝ[X]) : Prop :=
  p.natDegree = Fintype.card ι ∧ p.leadingCoeff = volume.real S ∧ p.coeff 0 = 1 ∧
  (∀ t : ℕ, p.eval (t : ℝ) = count S t) ∧
  ∀ t : ℕ, 0 < t → p.eval (-(t : ℝ)) =
    (-1 : ℝ)^Fintype.card ι * count (interior S) t

theorem ehrhart (V : Finset (ι → ℤ))
    (hi : (interior (convexHull ℝ (embedZ '' (V : Set (ι → ℤ))))).Nonempty) :
    ∃ p : ℝ[X], IsEhrhart (convexHull ℝ (embedZ '' (V : Set (ι → ℤ)))) p := by
  have hc := (V.finite_toSet.image embedZ).isCompact_convexHull ℝ
  rw [Set.image_eq_range] at hi hc ⊢
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨p,hd,he,hr⟩ := ehrhart_range (fun z : V => z.val) hi
  obtain ⟨hd',hl,h₀⟩ := top_coefficient hc (convex_convexHull ℝ _) hi hd he
  exact ⟨p,hd',hl,h₀,he,hr⟩

end AlgebraicLifting.Ehrhart
