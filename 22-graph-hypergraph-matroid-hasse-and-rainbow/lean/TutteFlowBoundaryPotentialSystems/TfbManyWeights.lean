import TutteFlowBoundaryPotentialSystems.TfbWeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace ManyWeights

theorem contraction {k : ℕ} (hk : 3 ≤ k) {t l : ℝ}
    (ht : 0 < t) (hs : t ≤ 1/6) (hl : 1 / (k : ℝ) + t ≤ l) :
    1 ≤ (1+t*l)^k * ((1-t)*(1-t^2)) := by
  have three : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  have kp : 0 < (k : ℝ) := by linarith only [three]
  have t2 : t^2 ≤ 1/3 := by linarith only [pow_le_pow_left₀ ht.le hs 2]
  have ns : 0 ≤ 1 - t := by linarith only [hs]
  have ns2 : 0 ≤ 1 - t^2 := by linarith only [t2]
  have hl0 : 0 ≤ l := (by positivity : 0 ≤ 1 / (k : ℝ) + t).trans hl
  have hkl : 1 + (k : ℝ)*t ≤ (k : ℝ)*l := by
    have mul := mul_le_mul_of_nonneg_left hl kp.le
    rwa [mul_add, mul_div_cancel₀ _ kp.ne'] at mul
  have bern : 1 + t + 3*t^2 ≤ (1 + t*l)^k := by
    refine le_trans ?_ (one_add_mul_le_pow (show -2 ≤ t*l by
      linarith only [mul_nonneg ht.le hl0]) k)
    linarith only [mul_le_mul_of_nonneg_left hkl ht.le,
      mul_le_mul_of_nonneg_right three (sq_nonneg t)]
  calc
    1 ≤ (1 + 3/2*t^2) * (1-t^2) := by
      linarith only [mul_le_mul_of_nonneg_right t2 (sq_nonneg t)]
    _ ≤ ((1+t+3*t^2) * (1-t)) * (1-t^2) := by
      refine mul_le_mul_of_nonneg_right ?_ ns2
      linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg t)]
    _ ≤ (1+t*l)^k * ((1-t)*(1-t^2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right bern (mul_nonneg ns ns2)

theorem scalar_decrease {k : ℕ} (hk : 3 ≤ k)
    {a b c t l : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) (hs : t ≤ 1/6) (high : 1 / (k : ℝ) + t ≤ l) (eq : b = a * (1 - t * l)) :
    b ^ k / ((1-t)*c) ≤ a ^ k / c * (1-t^2) := by
  have one : 0 < 1-t := by linarith only [hs]
  have zero : 0 ≤ 1-t^2 := by linarith only [pow_le_pow_left₀ ht.le hs 2]
  have lp : 0 ≤ l := (by positivity : 0 ≤ 1 / (k : ℝ) + t).trans high
  have step : b * (1+t*l) ≤ a := by
    rw [eq]
    linarith only [mul_nonneg ha.le (sq_nonneg (t*l))]
  rw [div_le_iff₀ (mul_pos one hc)]
  calc
    b ^ k ≤ b ^ k * ((1+t*l)^k * ((1-t)*(1-t^2))) :=
      le_mul_of_one_le_right (pow_nonneg hb.le _) (contraction hk ht hs high)
    _ = (b * (1+t*l))^k * ((1-t)*(1-t^2)) := by rw [mul_pow, mul_assoc]
    _ ≤ a^k * ((1-t) * (1-t^2)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) step k) (mul_nonneg one.le zero)
    _ = _ := by field_simp

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq E]

theorem product_bound {k : ℕ} (T : Fin k → D → E)
    (inj : Function.Injective (fun p : Fin k × D => T p.1 p.2))
    {w : E → ℝ} (hw : ∀ e, 0 < w e) (cap : ∀ e, w e ≤ 1) :
    (∏ e, w e) ≤ ∏ i, ∏ d, w (T i d) := by
  let t := fun p : Fin k × D => T p.1 p.2
  have le : (∏ e, w e) ≤ ∏ e ∈ Finset.univ.image t, w e :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun e _ => (hw e).le) (fun e _ _ => cap e)
  rw [Finset.prod_image (show Set.InjOn t _ from inj.injOn),
    Fintype.prod_prod_type] at le
  exact le

variable [DecidableEq D]

theorem det_lower {k : ℕ} (hk : 3 ≤ k) (A : Matrix E D ℝ) (T : Fin k → D → E)
    (inj : Function.Injective (fun p : Fin k × D => T p.1 p.2))
    (nonsing : ∀ i, (A.submatrix (T i) id).det ≠ 0)
    {w : E → ℝ} (hw : ∀ e, 0 < w e) (cap : ∀ e, w e ≤ 1) :
    (Weights.gram A w).PosDef ∧
    (∏ i, (A.submatrix (T i) id).det ^ 2) * (∏ e, w e) ≤ (Weights.gram A w).det ^ k := by
  have ti (i : Fin k) : Function.Injective (T i) := by
    intro a b hab
    exact congrArg Prod.snd (inj (a₁ := (i,a)) (a₂ := (i,b)) hab)
  let j : Fin k := ⟨0, by omega⟩
  refine ⟨(Weights.det_basis_le A _ (ti j) (nonsing j) hw).1, ?_⟩
  refine (mul_le_mul_of_nonneg_left (product_bound T inj hw cap)
    (Finset.prod_nonneg fun i _ => sq_nonneg (A.submatrix (T i) id).det)).trans ?_
  rw [← Finset.prod_mul_distrib]
  have step : (∏ i, (A.submatrix (T i) id).det ^ 2 * ∏ d, w (T i d)) ≤
      ∏ _i : Fin k, (Weights.gram A w).det :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg (fun d _ => (hw (T i d)).le)))
      (fun i _ => (Weights.det_basis_le A _ (ti i) (nonsing i) hw).2)
  simpa using step

noncomputable def cost (k : ℕ) (A : Matrix E D ℝ) (w : E → ℝ) : ℝ :=
  (Weights.gram A w).det ^ k / (∏ i, w i)

theorem bound_by_step {k : ℕ} (hk : 3 ≤ k) (A : Matrix E D ℝ) {w : E → ℝ} (hw : Weights.Admissible w)
    (pd : (Weights.gram A w).PosDef) {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/6)
    (step : ∀ v, Weights.Admissible v → (Weights.gram A v).PosDef ∧ cost k A w * (1-t^2) < cost k A v)
    (e : E) : w e * dotProduct (A e) ((Weights.gram A w)⁻¹.mulVec (A e)) ≤ 1/(k : ℝ) + t := by
  by_contra! high
  obtain ⟨pd', less⟩ := step _ (Weights.admissible_decrease hw ht hs e)
  apply less.not_ge
  rw [cost, cost, Weights.product_decrease]
  apply scalar_decrease hk pd.det_pos pd'.det_pos (Finset.prod_pos (fun i _ => hw.1 i)) ht hs high.le
  rw [Weights.gram_decrease, Weights.determinant_update pd]
  ring

end ManyWeights

/-- Approximate uniform leverage for an arbitrary packing of disjoint row bases. -/
theorem many_tree_weights {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (k : ℕ) (hk : 3 ≤ k) (A : Matrix E D ℝ) (T : Fin k → D → E)
    (inj : Function.Injective (fun p : Fin k × D => T p.1 p.2))
    (nonsing : ∀ i, (A.submatrix (T i) id).det ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (A.transpose * Matrix.diagonal w * A).PosDef ∧
      ∀ e, w e * dotProduct (A e)
        ((A.transpose * Matrix.diagonal w * A)⁻¹.mulVec (A e)) ≤ 1 / (k : ℝ) + δ := by
  let c := ∏ i, (A.submatrix (T i) id).det ^ 2
  have hc : 0 < c := Finset.prod_pos (fun i _ => sq_pos_of_ne_zero (nonsing i))
  have bounds (v : E → ℝ) (hv : Weights.Admissible v) :
      (Weights.gram A v).PosDef ∧ c ≤ ManyWeights.cost k A v := by
    obtain ⟨pd,le⟩ := ManyWeights.det_lower hk A T inj nonsing hv.1 hv.2
    exact ⟨pd, (le_div_iff₀ (Finset.prod_pos fun i _ => hv.1 i)).mpr le⟩
  let t := min δ (1/6)
  have ht : 0 < t := lt_min hδ (by norm_num)
  obtain ⟨w,hw,step⟩ := Weights.approx_minimum (ManyWeights.cost k A) hc ht
    (fun v hv => (bounds v hv).2)
  have pd := (bounds w hw).1
  refine ⟨w,hw.1,pd,fun e => ?_⟩
  exact (ManyWeights.bound_by_step hk A hw pd ht (min_le_right _ _)
    (fun v hv => ⟨(bounds v hv).1,step v hv⟩) e).trans (add_le_add_right (min_le_left _ _) _)

end Tfb
