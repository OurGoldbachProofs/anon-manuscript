module
public import BooleanFourierAndSunflowers.CubeExamples

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

theorem normalized_weight {r : ℝ} (hr : 3*r^2 = 1) (t : Index n) (c : ℝ) :
    3^t.card * (r^t.card * c)^2 = c^2 := by
  rw [mul_pow, ← mul_assoc, ← pow_mul, mul_comm t.card, pow_mul, ← mul_pow, hr,
    one_pow, one_mul]

theorem split_inf (i : Fin n) (f : Signal n) :
    inf f i = ∑ t ∈ (univ.erase i).powerset, coef f (insert i t)^2 := by
  have h := sum_sections (notMem_erase i univ) (fun s => if i ∈ s then coef f s ^ 2 else 0)
  rw [insert_erase (mem_univ _), powerset_univ] at h
  rw [inf_coef, h]
  rw [sum_eq_zero, zero_add]
  · simp
  · intro s hs
    exact ite_eq_right (fun hi => (mem_erase.mp ((mem_powerset.mp hs) hi)).1 rfl)

/-- Retain the lost fourth-order term in the last-coordinate argument. -/
theorem coordinate_deficit {r : ℝ} (hr : 3*r^2 = 1) (f : Signal n) (i : Fin n) :
    fourth (noise r f) + (8/9)*(inf f i)^2 ≤ (mass f)^2 := by
  let a := fun s : Index n => r^s.card * coef f s
  have hs := insert_deficit (notMem_erase i univ) (bonami_series _) a
  have he : weighted univ a = mass f := by
    unfold weighted a
    rw [powerset_univ,parseval]
    exact sum_congr rfl fun t _ => normalized_weight hr t _
  have hw : weighted (univ.erase i) (fun t => a (insert i t)) = inf f i / 3 := by
    rw [split_inf, sum_div, weighted]
    refine sum_congr rfl fun t ht => ?_
    have hnot : i ∉ t := fun hi => (mem_erase.mp (mem_powerset.mp ht hi)).1 rfl
    have h := normalized_weight hr (insert i t) (coef f (insert i t))
    unfold a
    rw [card_insert_of_notMem hnot] at h ⊢
    rw [pow_succ 3] at h
    linarith only [h]
  have eq : series univ a = noise r f := by funext x; simp [a,series,noise,synth]
  rw [insert_erase (mem_univ _),eq,hw,he] at hs
  linarith only [hs]

theorem constant_iff_zero (f : Signal n) :
    (∀ i, inf f i = 0) ↔ ∀ x, f x = avg f := by
  constructor
  · intro h x
    have he (t : Index n) (ht : t ≠ ∅) : coef f t = 0 := by
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
      have hm := h i
      rw [inf,parseval] at hm
      have hz := single_le_sum (f := fun u => coef (diff i f) u ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ t)
      rw [hm, coef_diff, ite_eq_left hi] at hz
      exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))
    rw [← congrFun (expansion f) x, synth, sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp
    · exact fun t _ ht => by rw [he t ht,zero_mul]
  · intro h i
    have hd : diff i f = fun _ => 0 := by funext x; simp [diff, h x, h (flip i x)]
    simp [inf,hd,mass,avg_const]

theorem threshold_equality {r : ℝ} (hr : 3*r^2 = 1) (f : Signal n) :
    fourth (noise r f) = (mass f)^2 ↔ ∀ x, f x = avg f := by
  constructor
  · intro h
    apply (constant_iff_zero f).mp
    intro i
    have he := coordinate_deficit hr f i
    nlinarith only [he,h]
  · intro h
    have e : f = fun x => avg f * chi ∅ x := funext fun x => by simp [h x]
    have eh : noise r f = f := by
      funext x
      conv => lhs; rw [e,noise_scale,noise_chi]
      simp [h x]
    rw [eh]
    have e₁ : fourth f = avg f ^ 4 := by
      exact (avg_congr (g := fun _ => avg f ^ 4) (fun x => by rw [h x])).trans (avg_const _)
    have e₂ : mass f = avg f ^ 2 := by
      exact (avg_congr (g := fun _ => avg f ^ 2) (fun x => by rw [h x])).trans (avg_const _)
    rw [e₁,e₂]
    ring

end BooleanFourierAndSunflowers.Cube
