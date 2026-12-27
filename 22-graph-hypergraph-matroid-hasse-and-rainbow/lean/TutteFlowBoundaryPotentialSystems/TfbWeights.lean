import TutteFlowBoundaryPotentialSystems.TfbGram

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Tfb

namespace Weights

theorem cubic_contraction {t : ℝ} (ht : 0 < t) (small : t ≤ 1/6) :
    (1 - t * (1/3 + t)) ^ 3 ≤ (1 - t) * (1 - t^2) := by
  have pos : 0 ≤ t * (1/3 + t) := by positivity
  have hi : t * (1/3 + t) ≤ t / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left small ht.le]
  have sq := pow_le_pow_left₀ pos hi 2
  linarith only [sq, pow_nonneg pos 3, pow_nonneg ht.le 3, sq_nonneg t]

theorem scalar_decrease {a b c t l : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) (hs : t ≤ 1/6) (high : 1/3 + t ≤ l) (eq : b = a * (1 - t * l)) :
    b ^ 3 / ((1-t)*c) ≤ a ^ 3 / c * (1-t^2) := by
  have one : 0 < 1-t := by linarith only [hs]
  have cmp : b ≤ a * (1 - t * (1/3 + t)) := by
    rw [eq]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left high ht.le) _) ha.le
  rw [div_le_iff₀ (mul_pos one hc)]
  calc
    b ^ 3 ≤ (a * (1 - t * (1/3+t)))^3 := pow_le_pow_left₀ hb.le cmp 3
    _ = a^3 * (1 - t * (1/3+t))^3 := mul_pow _ _ _
    _ ≤ a^3 * ((1-t) * (1-t^2)) :=
      mul_le_mul_of_nonneg_left (cubic_contraction ht hs) (pow_nonneg ha.le _)
    _ = _ := by field_simp

variable {E D : Type}

def Admissible (w : E → ℝ) : Prop := (∀ e, 0 < w e) ∧ ∀ e, w e ≤ 1

theorem approx_minimum (F : (E → ℝ) → ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (lower : ∀ w, Admissible w → c ≤ F w) :
    ∃ w, Admissible w ∧ ∀ v, Admissible v → F w * (1 - t^2) < F v := by
  let S := {x : ℝ | ∃ w, Admissible w ∧ F w = x}
  have ne : S.Nonempty := ⟨_, fun _ => 1, ⟨fun _ => one_pos, fun _ => le_rfl⟩, rfl⟩
  have bd : BddBelow S := by
    refine ⟨c, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact lower w hw
  have inc : 0 < c * t^2 := by positivity
  obtain ⟨_, ⟨w,hw,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf S) inc)
  refine ⟨w, hw, fun v hv => ?_⟩
  have lo := csInf_le bd (show F v ∈ S from ⟨v,hv,rfl⟩)
  linarith only [lt, lo, mul_le_mul_of_nonneg_right (lower w hw) (sq_nonneg t)]

variable [DecidableEq E]

noncomputable def decrease (w : E → ℝ) (e : E) (t : ℝ) : E → ℝ :=
  Function.update w e ((1-t)*w e)

theorem admissible_decrease {w : E → ℝ} (hw : Admissible w) {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/6)
    (e : E) : Admissible (decrease w e t) := by
  constructor
  · intro i
    by_cases h : i = e
    · rw [h, decrease, Function.update_self]
      exact mul_pos (by linarith only [hs]) (hw.1 e)
    · rw [decrease, Function.update_of_ne h]
      exact hw.1 i
  · intro i
    by_cases h : i = e
    · rw [h, decrease, Function.update_self]
      exact (mul_le_of_le_one_left (hw.1 e).le (sub_le_self _ ht.le)).trans (hw.2 e)
    · rw [decrease, Function.update_of_ne h]
      exact hw.2 i

variable [Fintype E]

theorem product_decrease (w : E → ℝ) (e : E) (t : ℝ) :
    (∏ i, decrease w e t i) = (1-t) * (∏ i, w i) := by
  rw [decrease, Finset.prod_update_of_mem (Finset.mem_univ e), Finset.sdiff_singleton_eq_erase,
    ← Finset.prod_erase_mul _ w (Finset.mem_univ e)]
  ring

theorem gram_decrease (A : Matrix E D ℝ) (w : E → ℝ) (e : E) (t : ℝ) :
    gram A (decrease w e t) = gram A w + (-(t * w e)) • Matrix.vecMulVec (A e) (A e) := by
  rw [sum_gram, sum_gram, ← Finset.sum_erase_add _ _ (Finset.mem_univ e),
    ← Finset.sum_erase_add _ (fun i => w i • Matrix.vecMulVec (A i) (A i)) (Finset.mem_univ e),
    add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [decrease, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · rw [decrease, Function.update_self, ← add_smul, sub_mul, one_mul, sub_eq_add_neg]

variable [Fintype D] [DecidableEq D]

noncomputable def cost (A : Matrix E D ℝ) (w : E → ℝ) : ℝ :=
  (gram A w).det ^ 3 / (∏ i, w i)

theorem bound_by_step (A : Matrix E D ℝ) {w : E → ℝ} (hw : Admissible w)
    (pd : (gram A w).PosDef) {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/6)
    (step : ∀ v, Admissible v → (gram A v).PosDef ∧ cost A w * (1-t^2) < cost A v)
    (e : E) : w e * dotProduct (A e) ((gram A w)⁻¹.mulVec (A e)) ≤ 1/3 + t := by
  by_contra! high
  obtain ⟨pd', less⟩ := step _ (admissible_decrease hw ht hs e)
  apply less.not_ge
  rw [cost, cost, product_decrease]
  apply scalar_decrease pd.det_pos pd'.det_pos (Finset.prod_pos (fun i _ => hw.1 i)) ht hs high.le
  rw [gram_decrease, determinant_update pd]
  ring

end Weights

/-- Three disjoint nonsingular row bases permit positive diagonal weights with
    every row leverage score at most one third plus any prescribed tolerance. -/
theorem three_tree_weights {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (A : Matrix E D ℝ) (T : Fin 3 → D → E)
    (inj : Function.Injective (fun p : Fin 3 × D => T p.1 p.2))
    (nonsing : ∀ i, (A.submatrix (T i) id).det ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (A.transpose * Matrix.diagonal w * A).PosDef ∧
      ∀ e, w e * dotProduct (A e)
        ((A.transpose * Matrix.diagonal w * A)⁻¹.mulVec (A e)) ≤ 1/3 + δ := by
  let c := ∏ i, (A.submatrix (T i) id).det ^ 2
  have hc : 0 < c := Finset.prod_pos (fun i _ => sq_pos_of_ne_zero (nonsing i))
  have bounds (v : E → ℝ) (hv : Weights.Admissible v) :
      (Weights.gram A v).PosDef ∧ c ≤ Weights.cost A v := by
    obtain ⟨pd,le⟩ := Weights.det_lower A T inj nonsing hv.1 hv.2
    exact ⟨pd, (le_div_iff₀ (Finset.prod_pos fun i _ => hv.1 i)).mpr le⟩
  let t := min δ (1/6)
  have ht : 0 < t := lt_min hδ (by norm_num)
  obtain ⟨w,hw,step⟩ := Weights.approx_minimum (Weights.cost A) hc ht
    (fun v hv => (bounds v hv).2)
  have pd := (bounds w hw).1
  refine ⟨w,hw.1,pd,fun e => ?_⟩
  exact (Weights.bound_by_step A hw pd ht (min_le_right _ _)
    (fun v hv => ⟨(bounds v hv).1,step v hv⟩) e).trans (add_le_add_right (min_le_left _ _) _)

end Tfb
