import PoissonMaster.Wall

namespace PoissonMaster
open Finset Matrix
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Euclidean contraction, expressed in coordinates to avoid a choice of
matrix norm. -/
def Contractive (A : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, ∑ i, (A.mulVec v i)^2 ≤ ∑ i, (v i)^2

theorem projectionBound (A : Matrix ι ι ℝ) (hA : Contractive A)
    (S T : ι → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ i j, S i → ¬T j → A i j = 0) (v : ι → ℝ) :
    ∑ i with S i, (A.mulVec v i)^2 ≤ ∑ j with T j, (v j)^2 := by
  let w := fun j => if T j then v j else 0
  calc
    _ = ∑ i with S i, (A.mulVec w i)^2 := by
      apply sum_congr rfl
      intro i hi
      have eq : A.mulVec v i = A.mulVec w i := by
        apply sum_congr rfl
        intro j _
        by_cases ht : T j
        · simp [w, ht]
        simp [h i j (mem_filter.mp hi).2 ht]
      rw [eq]
    _ ≤ ∑ i, (A.mulVec w i)^2 := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun i _ _ => sq_nonneg _)
    _ ≤ ∑ j, (w j)^2 := hA w
    _ = _ := by rw [sum_filter]; simp [w, ite_pow]

theorem prefixProjection (A : Matrix ι ι ℝ) (hA : Contractive A)
    (s : ι → ℝ) (h z : ℝ) (zone : ∀ i j, s i + s j ≤ h → A i j = 0)
    (v : ι → ℝ) :
    ∑ i with s i ≤ z, (A.mulVec v i)^2 ≤ ∑ j with h-z < s j, (v j)^2 :=
  projectionBound A hA _ _ (fun i j hi hj => zone i j (by linarith)) v

theorem abelStep (w x : ι → ℝ) (z a : ℝ) (ha : z < a)
    (gap : ∀ i, z < w i → a ≤ w i) :
    ∑ i, max 0 (w i-z) * x i =
      (a-z)*(∑ i with a ≤ w i, x i) + ∑ i, max 0 (w i-a) * x i := by
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : z < w i
  · rw [ite_eq_left (gap i h), max_eq_right (by linarith : 0 ≤ w i-z),
        max_eq_right (sub_nonneg.mpr (gap i h))]
    ring
  rw [ite_eq_right (by linarith : ¬a ≤ w i), max_eq_left (by linarith : w i-z ≤ 0),
      max_eq_left (by linarith : w i-a ≤ 0)]
  ring

/-- Summation by parts on the common sorted list of breakpoints, allowing ties. -/
theorem abelDomination (w u x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ t : ℝ, 0 < t → ∑ i with t ≤ w i, x i ≤ ∑ j with t ≤ u j, y j) :
    ∑ i, w i * x i ≤ ∑ j, u j * y j := by
  have aux (S : Finset ℝ) (z : ℝ) (hz : 0 ≤ z) (hs : ∀ b ∈ S, z < b)
      (W : ∀ i, z < w i → w i ∈ S) (U : ∀ i, z < u i → u i ∈ S) :
      ∑ i, max 0 (w i-z) * x i ≤ ∑ j, max 0 (u j-z) * y j := by
    induction S using induction_on_min generalizing z with
    | empty =>
      have f (i : ι) := sub_nonpos.mpr (le_of_not_gt (fun ht => notMem_empty _ (W i ht)))
      have g (i : ι) := sub_nonpos.mpr (le_of_not_gt (fun ht => notMem_empty _ (U i ht)))
      simp [max_eq_left (f _), max_eq_left (g _)]
    | insert a S low ih =>
      have ha := hs a (mem_insert_self a S)
      have gap (v : ι → ℝ) (V : ∀ i, z < v i → v i ∈ insert a S) (i : ι)
          (hi : z < v i) : a ≤ v i := by
        rcases mem_insert.mp (V i hi) with e|e
        · exact e.ge
        exact (low _ e).le
      rw [abelStep w x z a ha (gap w W), abelStep u y z a ha (gap u U)]
      exact add_le_add (mul_le_mul_of_nonneg_left (h a (hz.trans_lt ha)) (sub_nonneg.mpr ha.le))
        (ih a (hz.trans ha.le) low
          (fun i hi => (mem_insert.mp (W i (ha.trans hi))).resolve_left hi.ne')
          (fun i hi => (mem_insert.mp (U i (ha.trans hi))).resolve_left hi.ne'))
  have k := aux ((univ.image w ∪ univ.image u).filter (0 < ·)) 0 le_rfl
    (fun _ h' => (mem_filter.mp h').2)
    (fun i hi => by simp [hi]) (fun i hi => by simp [hi])
  simpa only [sub_zero, max_eq_right (hw _), max_eq_right (hu _)] using k

theorem signedGram (A : Matrix ι ι ℝ) (hA : Contractive A) (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (support : ∀ i j, A i j ≠ 0 → 1 ≤ w i * w j) :
    |∑ i, v i * A.mulVec v i| ≤ ∑ i, w i * v i ^ 2 := by
  have ab := abelDomination (fun i => (w i)⁻¹) w (fun i => (A.mulVec v i)^2)
    (fun i => (v i)^2) (fun i => inv_nonneg.mpr (hw i)) hw (fun t _ =>
      projectionBound A hA _ _ (by
        intro i j hi hj
        by_contra hn
        have h := support i j hn
        have h0 : 0 < w i := lt_of_le_of_ne (hw i) (by
          intro e; rw [← e, zero_mul] at h; norm_num at h)
        exact hj (hi.trans ((inv_le_iff_one_le_mul₀ h0).mpr (by rwa [mul_comm])))) v)
  have term (i : ι) : 2 * |v i * A.mulVec v i| ≤
      w i * v i^2 + (w i)⁻¹ * (A.mulVec v i)^2 := by
    rcases (hw i).eq_or_lt with e|p
    · have row (j : ι) : A i j = 0 := by
        by_contra hn
        have h := support i j hn
        rw [← e, zero_mul] at h; norm_num at h
      simp [mulVec, dotProduct, row, ← e]
    rw [abs_mul]
    field_simp
    nlinarith only [sq_nonneg (w i * |v i| - |A.mulVec v i|), sq_abs (v i),
      sq_abs (A.mulVec v i), congrArg (fun z => w i ^ 2 * z) (sq_abs (v i))]
  have h := sum_le_sum (s := univ) (fun i _ => term i)
  rw [sum_add_distrib, ← mul_sum] at h
  linarith only [h, ab, abs_sum_le_sum_abs (fun i => v i * A.mulVec v i) univ]

theorem signedLayerBound (A : Matrix ι ι ℝ) (hA : Contractive A)
    (s : ι → ℝ) (h : ℝ) (zone : ∀ i j, s i + s j ≤ h → A i j = 0)
    (empty : ∀ i j, s i = 0 ∨ s j = 0 → A i j = 0)
    (a : ℝ → ℝ) (pos : ∀ t, 0 < a t)
    (pair : ∀ x y, h < x+y → 1 ≤ a x * a y) (v : ι → ℝ) :
    |∑ i, v i * A.mulVec v i| ≤ ∑ i, (if s i = 0 then 0 else a (s i)) * v i^2 := by
  apply signedGram A hA _ v
  · intro i; split <;> [exact le_rfl; exact (pos _).le]
  intro i j hij
  have ne : ¬(s i = 0 ∨ s j = 0) := fun p => hij (empty _ _ p)
  rw [ite_eq_right (not_or.mp ne).1, ite_eq_right (not_or.mp ne).2]
  exact pair _ _ (lt_of_not_ge fun le => hij (zone i j le))

/-- A finite incidence measure. The two marginals record available translation
length and the sum of deletable jumps, before Young's inequality is used. -/
theorem finiteWall {E : Type*} [Fintype E] (k : ℝ) (hk : 0 < k)
    (s mass center : ι → ℝ) (x weight parent child : E → ℝ)
    (hx : ∀ e, 0 < x e) (hw : ∀ e, 0 ≤ weight e)
    (hc : ∀ i, center i ^ 2 ≤ (1-s i)*mass i)
    (hparent : ∑ e, weight e * (parent e ^ 2 / x e) ≤ ∑ i, (1-s i)*mass i/2)
    (hchild : ∑ e, weight e * (x e * child e ^ 2) ≤ ∑ i, s i*mass i) :
    (∑ i, k*center i^2) + 2*(∑ e, weight e * (parent e * child e)) ≤
      (∑ i, mass i) / wall k := by
  have hp := (wallRoot k hk).1
  have edge (e : E) : 2*(weight e*(parent e*child e)) ≤
      wall k * (weight e*(parent e^2/x e)) + (wall k)⁻¹*(weight e*(x e*child e^2)) := by
    convert mul_le_mul_of_nonneg_left (young (parent e) (child e) (x e) k (hx e) hk) (hw e)
      using 1 <;> ring
  have edges := sum_le_sum (s := univ) (fun e _ => edge e)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at edges
  refine (add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) hk.le)
    (edges.trans (add_le_add (mul_le_mul_of_nonneg_left hparent hp.le)
      (mul_le_mul_of_nonneg_left hchild (inv_nonneg.mpr hp.le))))).trans_eq ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  linear_combination mass i * budget k (s i) hk

end
end PoissonMaster
