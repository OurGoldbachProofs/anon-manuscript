import CondensedAnalytic.OperatorIdeals.C3Buckets

/-! Grouping equal partitions before charging for the rank-one terms. -/
noncomputable section
open Finset
namespace CondensedAnalytic.OperatorIdeals.C3
variable {ι κ β : Type} [Fintype ι] [Fintype κ]

def mark (p : ℕ) [DecidableEq β] (z w : β) : ℝ :=
  if z = w then 1 else -1 / ((p:ℝ)-1)

theorem weighted_cost [Fintype β] (f : κ → ι → β) (x : κ → β → ι → ℝ)
    (c : κ → ℝ) (hc : ∀ k, 0 ≤ c k) (hs : ∑ k, c k ≤ 1)
    (hx : ∀ k z h, |x k z h| ≤ c k) :
    HalfCost (fun i h => ∑ k, x k (f k i) h)
      (Fintype.card κ * (Fintype.card β : ℝ) * Fintype.card ι) := by
  classical
  let y (t : κ × β) (i : ι) : ℝ := if f t.1 i = t.2 then 1 else 0
  let u (t : κ × β) := x t.1 t.2
  let w (t : κ × β) := ‖u t‖ * ∑ i, |y t i|
  refine ⟨κ × β,inferInstance,u,y,?_,?_⟩
  · intro i j
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    simp [u,y]
  have hw (t) : 0 ≤ w t := by unfold w; positivity
  have hu (t) : ‖u t‖ ≤ c t.1 :=
    (pi_norm_le_iff_of_nonneg (hc _)).mpr fun j =>
      (Real.norm_eq_abs _).trans_le (hx _ _ _)
  have hw' : ∑ t, w t ≤ Fintype.card ι := by
    calc
      _ ≤ ∑ t : κ × β, c t.1 * ∑ i, |y t i| :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hu t)
          (sum_nonneg fun _ _ => abs_nonneg _)
      _ = (∑ k, c k) * Fintype.card ι := by
        rw [Fintype.sum_prod_type,sum_mul]
        exact sum_congr rfl fun k _ => by simp only [y,← mul_sum,bucket_mass]
      _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) hs
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : κ × β => (1:ℝ)) (fun t => Real.sqrt (w t))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
    Nat.cast_mul,Real.sq_sqrt (hw _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left hw' (by positivity))

variable [DecidableEq β] {p : ℕ}

lemma mark_bound (hp : 3 ≤ p) (z w : β) : |mark p z w| ≤ 1 := by
  unfold mark
  split
  · simp
  have hp' : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith : (0:ℝ) < p - 1)]
  exact (div_le_iff₀ (by linarith : (0:ℝ) < p - 1)).mpr (by linarith)

def test (p : ℕ) (f : κ → ι → β) (k : κ) (i h : ι) := mark p (f k i) (f k h)

def avgTest (p : ℕ) (f : κ → ι → β) (i h : ι) :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ k, test p f k i h

lemma class_cost [Fintype β] [Nonempty κ] {d : ℕ} (hp : 3 ≤ p) (f : κ → ι → β)
    (hdup : ∀ k, ∃ u : Fin d → κ, Function.Injective u ∧ ∀ j, test p f (u j) = test p f k) :
    ∃ r : ℕ, r*d ≤ Fintype.card κ ∧
      HalfCost (avgTest p f) ((r:ℝ) * Fintype.card β * Fintype.card ι) := by
  classical
  let T := test p f
  let S := univ.image T
  let g (k : κ) : ↥S := ⟨T k,mem_image_of_mem _ (mem_univ _)⟩
  have hg (z : ↥S) : ∃ k, g k = z := by
    obtain ⟨k,_,hk⟩ := mem_image.mp z.property
    exact ⟨k,Subtype.ext hk⟩
  choose rep hrep using hg
  let q (z : ↥S) := (univ.filter fun k => g k = z).card
  have hq (z : ↥S) : d ≤ q z := by
    obtain ⟨u,hu,he⟩ := hdup (rep z)
    have hv (j : Fin d) : g (u j) = z := (Subtype.ext (he j)).trans (hrep z)
    simpa only [card_univ,Fintype.card_fin] using card_le_card_of_injOn
      (s := univ) (t := univ.filter fun k => g k = z) u
      (fun j _ => mem_filter.mpr ⟨mem_univ _,hv j⟩) hu.injOn
  have hsum : ∑ z, q z = Fintype.card κ := by
    simpa [q] using sum_fiberwise univ g (fun _ => (1 : ℕ))
  refine ⟨Fintype.card ↥S,?_,?_⟩
  · rw [← hsum]
    simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) fun z _ => hq z
  let c (z : ↥S) := (Fintype.card κ : ℝ)⁻¹ * q z
  let x (z : ↥S) (b : β) (h : ι) := c z * mark p b (f (rep z) h)
  have hc (z) : 0 ≤ c z := by unfold c; positivity
  have hcs : ∑ z, c z ≤ 1 := by
    have hm : 0 < (Fintype.card κ:ℝ) := by positivity
    simp only [c,← mul_sum,← Nat.cast_sum,hsum,inv_mul_cancel₀ hm.ne',le_refl]
  have hx (z b h) : |x z b h| ≤ c z := by
    unfold x
    rw [abs_mul,abs_of_nonneg (hc z)]
    exact mul_le_of_le_one_right (hc z) (mark_bound hp _ _)
  have he : avgTest p f = fun i h => ∑ z, x z (f (rep z) i) h := by
    funext i h
    rw [avgTest,← sum_fiberwise univ g (fun k => test p f k i h),mul_sum]
    apply sum_congr rfl
    intro z _
    have hz (k) (hk : k ∈ univ.filter fun a => g a = z) :
        test p f k i h = mark p (f (rep z) i) (f (rep z) h) := by
      have heq := ((mem_filter.mp hk).2).trans (hrep z).symm
      exact congrFun (congrFun (congrArg Subtype.val heq) i) h
    rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,← mul_assoc]
  rw [he]
  exact weighted_cost (f ∘ rep) x c hc hcs hx

end CondensedAnalytic.OperatorIdeals.C3
