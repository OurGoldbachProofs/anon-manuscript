import CondensedAnalytic.OperatorIdeals.LowerProjection

/-! Capped quadratic sums detect the half-price of countable decompositions.
Only the finitely many breakpoints on the comparison side are needed. -/

noncomputable section
namespace CondensedApex.Half
open Finset

def cap (t a x : ℝ) : ℝ := min x t - a * min x t ^ 2

variable {ι : Type} [Fintype ι] {v : ι → ℝ} {w : ℕ → ℝ}

lemma cap_sum (hw : ∀ i, 0 ≤ w i) (hs : Summable w) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun i => min (w i) t ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (hs.mul_left t)
  rw [sq]
  exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min (hw i) ht) ht

lemma cap_step {m t x a : ℝ} (hm : 0 ≤ m) (ht : m < t) :
    cap m (1/(t+m)) x + (1/(t+m)-a)*min x t ^ 2 ≤ cap t a x := by
  have h : 0 < t+m := by linarith
  by_cases hx : x ≤ m
  · simp only [cap,min_eq_left hx,min_eq_left (hx.trans ht.le)]
    exact le_of_eq (by ring)
  have h₁ : m ≤ min x t := le_min (le_of_not_ge hx) ht.le
  rw [cap,cap,min_eq_right (le_of_not_ge hx)]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (min_le_right x t))]

lemma cap_eq {m t x a : ℝ} (hm : 0 ≤ m) (ht : m < t) (hx : min x t ≤ m ∨ min x t = t) :
    cap t a x = cap m (1/(t+m)) x + (1/(t+m)-a)*min x t ^ 2 := by
  have h : 0 < t+m := by linarith
  unfold cap
  rw [show min x m = min (min x t) m by rw [min_assoc,min_eq_right ht.le]]
  rcases hx with hx|hx
  · rw [min_eq_left hx]; ring
  rw [hx,min_eq_right ht.le]
  field_simp
  ring

lemma interpolation (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (hc : ∀ t : ℝ, 0 ≤ t → ∑ i, min (v i) t ^ 2 ≤ ∑' i, min (w i) t ^ 2)
    (s : Finset ℝ) (h₀ : 0 ∈ s) {t a : ℝ} (hmem : t ∈ s)
    (ht : ∀ z ∈ s, z ≤ t) (hz : ∀ i, min (v i) t ∈ s) (ha : 2*a*t ≤ 1) :
    ∑ i, cap t a (v i) ≤ ∑' i, cap t a (w i) := by
  induction s using Finset.strongInductionOn generalizing t a with
  | _ s ih =>
    rcases (ht _ h₀).eq_or_lt with he|hp
    · subst t
      simp [cap,min_eq_right (hv _),min_eq_right (hw _)]
    let u := s.erase t
    have hu : 0 ∈ u := mem_erase.mpr ⟨hp.ne,h₀⟩
    let m := u.max' ⟨0,hu⟩
    have hm : 0 ≤ m := le_max' _ _ hu
    have hm' : m ∈ u := max'_mem _ _
    have hmt : m < t :=
      lt_of_le_of_ne (ht _ (mem_erase.mp hm').2) (mem_erase.mp hm').1
    have hpos : 0 < t+m := by linarith
    let b := 1/(t+m)
    have hb : 2*b*m ≤ 1 := by unfold b; field_simp; linarith
    have hab : 0 ≤ b-a := by
      apply sub_nonneg.mpr
      apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
      calc
        2*t*a ≤ 1 := by linarith
        _ ≤ 2*t*b := by unfold b; field_simp; linarith
    have hcase (i : ι) : min (v i) t ≤ m ∨ min (v i) t = t := by
      by_cases he : min (v i) t = t
      · exact Or.inr he
      exact Or.inl (le_max' u _ (mem_erase.mpr ⟨he,hz i⟩))
    have hu' (i : ι) : min (v i) m ∈ u := by
      rw [show min (v i) m = min (min (v i) t) m by rw [min_assoc,min_eq_right hmt.le]]
      rcases hcase i with h|h
      · rw [min_eq_left h]
        exact mem_erase.mpr ⟨(h.trans_lt hmt).ne,hz i⟩
      rw [h,min_eq_right hmt.le]
      exact hm'
    have hsum := ih u (erase_ssubset hmem) hu hm' (fun z h => le_max' _ _ h) hu' hb
    have hs' (z c : ℝ) (hz' : 0 ≤ z) : Summable (fun i => cap z c (w i)) := by
      have hmin : Summable (fun i => min (w i) z) :=
        Summable.of_nonneg_of_le (fun i => le_min (hw i) hz') (fun i => min_le_left _ _) hs
      exact hmin.sub ((cap_sum hw hs hz').mul_left c)
    have ht' := cap_sum hw hs hp.le
    calc
      _ = (∑ i, cap m b (v i)) + (b-a) * ∑ i, min (v i) t ^ 2 := by
        rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun i _ => cap_eq hm hmt (hcase i)
      _ ≤ (∑' i, cap m b (w i)) + (b-a) * ∑' i, min (w i) t ^ 2 :=
        add_le_add hsum (mul_le_mul_of_nonneg_left (hc t hp.le) hab)
      _ ≤ _ := hasSum_le (fun i => cap_step hm hmt)
        ((hs' m b hm).hasSum.add (ht'.hasSum.mul_left (b-a))) (hs' t a hp.le).hasSum

theorem capped (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (hc : ∀ t : ℝ, 0 ≤ t → ∑ i, min (v i) t ^ 2 ≤ ∑' i, min (w i) t ^ 2) :
    ∑ i, v i ≤ ∑' i, w i := by
  let s := insert (0:ℝ) (univ.image v)
  have h₀ : 0 ∈ s := mem_insert_self ..
  let t := s.max' ⟨0,h₀⟩
  have ht : 0 ≤ t := le_max' _ _ h₀
  have hm (i : ι) : v i ∈ s := mem_insert_of_mem (mem_image_of_mem v (mem_univ i))
  have he (i : ι) : min (v i) t = v i := min_eq_left (le_max' s _ (hm i))
  have h := interpolation hv hw hs hc s h₀ (show t ∈ s from max'_mem _ _)
    (fun z h => le_max' _ _ h) (fun i => by rw [he]; exact hm i)
    (show 2*(0:ℝ)*t ≤ 1 by simp)
  simp only [cap,zero_mul,sub_zero,he] at h
  exact h.trans (Summable.tsum_le_tsum (fun i => min_le_left _ _)
    (Summable.of_nonneg_of_le (fun i => le_min (hw i) ht) (fun i => min_le_left _ _) hs) hs)

end CondensedApex.Half
