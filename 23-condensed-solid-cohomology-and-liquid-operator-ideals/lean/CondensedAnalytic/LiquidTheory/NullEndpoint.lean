import CondensedAnalytic.LiquidTheory.RowCriterion

/-! The endpoint space of real sequences converging to zero with the
supremum norm. Output atoms are finitely supported, so the lifting loses
neither summability nor the quantitative constant. -/
noncomputable section
open Module Finset Filter
open scoped ENNReal Topology
namespace CondensedAnalytic.LiquidTheory.Mixed
variable {p q : ℝ≥0∞} {n m : ℕ}
open Approx Spectrum

def nullSpace : Submodule ℝ (LSeq ∞) where
  carrier := {x | Tendsto (x : ℕ → ℝ) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {x y} hx hy := by
    change Tendsto (x : ℕ → ℝ) _ _ at hx
    change Tendsto (y : ℕ → ℝ) _ _ at hy
    simpa only [add_zero] using! hx.add hy
  smul_mem' c x hx := by
    change Tendsto (x : ℕ → ℝ) _ _ at hx
    simpa only [smul_zero] using! hx.const_smul c

lemma null_closed : IsClosed (nullSpace : Set (LSeq ∞)) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε/2) (half_pos he)
  have h : Tendsto (y : ℕ → ℝ) atTop (𝓝 0) := hy
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos he)] with i hi
  have hk : dist (x i) (y i) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x-y) i
  exact (dist_triangle (x i) (y i) 0).trans_lt (by linarith)

instance null_complete : CompleteSpace nullSpace := @IsClosed.completeSpace_coe _ _ _ _ null_closed

def toBounded := nullSpace.subtypeL

lemma sparse_null {y : LSeq ∞} (h : (Function.support (y : ℕ → ℝ)).Finite) : y ∈ nullSpace := by
  change Tendsto (y : ℕ → ℝ) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [h.compl_mem_cofinite] with i hi
  exact (not_ne_iff.mp hi).symm

variable [Fact (1 ≤ p)] {c : ℕ} {a r σ K : ℝ}

lemma null_sum (φ : ℕ → LSeq p →L[ℝ] ℝ) (y : ℕ → nullSpace)
    {U : LSeq p →L[ℝ] nullSpace} (h : HasSum (atoms φ y) U) :
    HasSum (atoms φ (toBounded ∘ y)) (toBounded.comp U) := by
  let A : (LSeq p →L[ℝ] nullSpace) →L[ℝ] (LSeq p →L[ℝ] LSeq ∞) := toBounded.postcomp _
  apply (h.map A A.continuous).congr_fun
  intro i
  rfl

lemma include_liquid {U : LSeq p →L[ℝ] nullSpace} (h : LiquidExpansion U a) :
    LiquidExpansion (toBounded.comp U) a := by
  obtain ⟨φ,y,hs,hw⟩ := h
  exact ⟨_,_,null_sum _ _ hs,hw⟩

theorem Rows.null_liquid (D : Rows c) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hk : 0 ≤ K) (h : D.Bound σ K) (ha : 0 < a) (hu : a ≤ 1) (he : gap p ∞ a < σ) :
    ∃ U : LSeq p →L[ℝ] nullSpace, D.Realizes (toBounded.comp U) ∧ LiquidExpansion U a := by
  obtain ⟨r,hr,hr',he'⟩ := choose_rate p ∞ ha he
  obtain ⟨T,hT,φ,y,hs,hw,hs',_⟩ := D.construct p ∞ hk h hr (hr'.trans_le hu) he'
  let v : ℕ → nullSpace := fun i => ⟨y i,sparse_null (hs' i)⟩
  have hm : Summable (size φ y) := moment_sum (size_nn _ _) hr (hr'.trans_le hu) hw
  have hv : Summable (atoms φ v) := hm.of_norm_bounded fun i => (atom_norm φ v i).le
  have heq : toBounded.comp (∑' i, atoms φ v i) = T := (null_sum φ v hv.hasSum).unique hs
  exact ⟨_,heq.symm ▸ hT,φ,v,hv.hasSum,r,hr,hr',hw⟩

theorem Rows.null_criterion (D : Rows c) (hp : p ≤ 2) (hk : 0 ≤ K) (h : D.Bound σ K)
    {U : LSeq p →L[ℝ] nullSpace} (hT : D.Realizes (toBounded.comp U))
    {k : ℝ} (hk' : 0 < k) (hc : Corners (toBounded.comp U) le_top σ k)
    (ha : 0 < a) (hu : a ≤ 1) :
    LiquidExpansion U a ↔ gap p ∞ a < σ := by
  refine ⟨fun hx => strict_lower hp le_top hk' hc hu (include_liquid hx),fun he => ?_⟩
  obtain ⟨V,hV,hx⟩ := D.null_liquid p hk h ha hu he
  have heq : V = U := ContinuousLinearMap.ext fun z =>
    Subtype.ext (DFunLike.congr_fun (D.only_one hV hT) z)
  exact heq ▸ hx

end CondensedAnalytic.LiquidTheory.Mixed
