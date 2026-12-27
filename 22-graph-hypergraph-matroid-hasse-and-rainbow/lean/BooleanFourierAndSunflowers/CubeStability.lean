module
public import BooleanFourierAndSunflowers.CubeQuadratic

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

def projection (f : Signal n) : Signal n :=
  synth fun s => if s.card ≤ 1 then coef f s else 0
def tail (f : Signal n) := ∑ s : Index n with 1 < s.card, (coef f s)^2
def distSq (f g : Signal n) := mass (fun x => f x - g x)

theorem projected (f : Signal n) (s : Index n) :
    coef (projection f) s = if s.card ≤ 1 then coef f s else 0 := coef_synth _ _

theorem projection_low (f : Signal n) : Low 1 (projection f) := by
  intro s hs
  rw [projected, ite_eq_right (not_le.mpr hs)]

theorem tail_nonneg (f : Signal n) : 0 ≤ tail f := sum_nonneg fun _ _ => sq_nonneg _

theorem split_energy (f : Signal n) : mass (projection f) + tail f = mass f := by
  rw [parseval, tail, sum_filter, ← sum_add_distrib, parseval]
  refine sum_congr rfl fun s _ => ?_
  rw [projected]
  rcases le_or_gt s.card 1 with h|h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

theorem projection_error (f : Signal n) : distSq (projection f) f = tail f := by
  rw [distSq, parseval, tail, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  have he : coef (fun x => projection f x - f x) s = coef (projection f) s - coef f s := by
    simp only [coef, sub_mul, avg_sub]
  rw [he, projected]
  rcases le_or_gt s.card 1 with h|h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

theorem proj_contraction {f : Signal n} (hf : Signed f) : mass (projection f) ≤ 1 := by
  linarith only [split_energy f, signed_mass hf, tail_nonneg f]

theorem mixed_fourth {p : Signal n} (hp : Low 1 p) (hm : mass p ≤ 1) :
    avg (fun x => (p x)^2 * (defect p x)^2) ≤ 27 * mass (defect p) := by
  have hs := avg_cs (square p) (square (defect p))
  have he (g : Signal n) : mass (square g) = fourth g := by
    exact avg_congr fun _ => by unfold square; ring
  rw [he, he] at hs
  have h₁ : fourth p ≤ 9 := (low_fourth hp).trans (by
    simpa [show (3:ℝ)^2 = 9 by norm_num] using pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mass_nn p))
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3)) 2)
  have hu := mul_le_mul h₁ (low_fourth (low_defect hp))
    ((mass_nn (square (defect p))).trans (he _).le) (by norm_num)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (mass_nn _))
  exact hs.trans (hu.trans (by exact le_of_eq (by ring)))

theorem product_bound {p f : Signal n} (hp : Low 1 p) (hm : mass p ≤ 1)
    (hf : Signed f) :
    mass (fun x => (p x + f x) * defect p x) ≤ 56 * mass (defect p) := by
  have h₁ : mass (fun x => (p x + f x) * defect p x) ≤
      avg (fun x => 2 * (p x ^ 2 * defect p x ^ 2) + 2 * (defect p x ^ 2)) := by
    apply avg_mono
    intro x
    have he : f x ^ 2 = 1 := by rcases hf x with e|e <;> norm_num [e]
    rw [mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg (p x - f x)) (sq_nonneg (defect p x)),
      congrArg (· * defect p x ^ 2) he]
  rw [avg_add, avg_scale, avg_scale] at h₁
  have h₂ := mixed_fourth hp hm
  unfold mass at *
  linarith only [h₁, h₂]

theorem defect_bound {f : Signal n} (hf : Signed f) :
    mass (defect (projection f)) ≤ 56 * tail f := by
  let p := projection f
  let h := defect p
  have he : avg (fun x => (p x - f x) * ((p x + f x) * h x)) = mass h := by
    apply avg_congr
    intro x
    unfold h defect
    rcases hf x with e|e <;> rw [e] <;> ring
  have hc := avg_cs (fun x => p x - f x) (fun x => (p x + f x) * h x)
  rw [he, show mass (fun x => p x - f x) = tail f from projection_error f] at hc
  have hu := hc.trans (mul_le_mul_of_nonneg_left (product_bound (projection_low f)
    (proj_contraction hf) hf) (tail_nonneg _))
  rcases (mass_nn h).eq_or_lt with hz|hz
  · rw [← show 0 = mass (defect (projection f)) from hz]
    exact mul_nonneg (by norm_num) (tail_nonneg _)
  · apply le_of_mul_le_mul_right _ hz
    change mass h * mass h ≤ 56 * tail f * mass h
    change mass h ^ 2 ≤ tail f * (56 * mass h) at hu
    linarith only [hu]


theorem defect_identity {p : Signal n} (hp : Low 1 p) :
    mass (defect p) =
      3 * (mass p)^2 - 2 * (∑ s, coef p s ^ 4) - 2 * mass p + 1 := by
  have he : mass (defect p) = avg (fun x => p x ^ 4 - 2 * p x ^ 2 + 1) :=
    avg_congr fun _ => by unfold defect; ring
  rw [he, avg_add, avg_sub, avg_scale, avg_const, ← affine_fourth hp]
  rfl

theorem distance_char {f : Signal n} (hf : Signed f) (s : Index n)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    distSq f (fun x => c * chi s x) = 2 - 2 * c * coef f s := by
  have he : distSq f (fun x => c * chi s x) =
      avg (fun x => 2 - 2 * c * (f x * chi s x)) := by
    apply avg_congr
    intro x
    change (f x - c * chi s x)^2 = _
    have hu := chi_sq s x
    rcases hf x with e|e <;> rcases hc with k|k <;> rw [e,k] <;> linarith only [hu]
  rw [he, avg_sub, avg_const, avg_scale]
  rfl

theorem coef_bound {f : Signal n} (hf : Signed f) (s : Index n) : |coef f s| ≤ 1 := by
  have h := single_le_sum (f := fun t => coef f t ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ s)
  rw [← parseval, signed_mass hf] at h
  exact le_of_sq_le_sq (by simpa using h : |coef f s|^2 ≤ (1:ℝ)^2) one_pos.le

theorem large_coef {f : Signal n} (hf : Signed f) :
    ∃ s : Index n, s.card ≤ 1 ∧ 1 - |coef f s| ≤ 30 * tail f := by
  let d := univ.filter fun t : Index n => t.card ≤ 1
  have hd : d.Nonempty := ⟨∅, by simp [d]⟩
  obtain ⟨s, hs, hm⟩ := exists_max_image d (fun t => |coef f t|) hd
  refine ⟨s, (mem_filter.mp hs).2, ?_⟩
  have hmax (t) : |coef (projection f) t| ≤ |coef f s| := by
    rw [projected]
    split
    next h => exact hm t (mem_filter.mpr ⟨mem_univ _,h⟩)
    next => simp
  have ha := coef_bound hf s
  have hb : (∑ t, coef (projection f) t ^ 4) ≤ |coef f s| := by
    calc
      _ ≤ ∑ t, |coef f s| * coef (projection f) t ^ 2 := by
        apply sum_le_sum
        intro t _
        have hx : coef (projection f) t ^ 2 ≤ |coef f s| := by
          rw [← sq_abs]
          rw [sq]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((hmax t).trans ha)).trans (hmax t)
        convert mul_le_mul_of_nonneg_right hx (sq_nonneg (coef (projection f) t)) using 1
        ring
      _ ≤ _ := by
        rw [← mul_sum, ← parseval]
        exact mul_le_of_le_one_right (abs_nonneg _) (proj_contraction hf)
  have hu := defect_bound hf
  rw [defect_identity (projection_low f)] at hu
  linarith only [hu, hb, split_energy f, signed_mass hf, sq_nonneg (mass (projection f) - 1)]

theorem fkn {f : Signal n} (hf : Signed f) :
    ∃ (s : Index n) (c : ℝ), s.card ≤ 1 ∧ (c = 1 ∨ c = -1) ∧
      distSq f (fun x => c * chi s x) ≤ 60 * tail f := by
  obtain ⟨s, hs, hu⟩ := large_coef hf
  rcases le_total 0 (coef f s) with h|h
  · refine ⟨s, 1, hs, Or.inl rfl, ?_⟩
    rw [distance_char hf s (Or.inl rfl)]
    rw [abs_of_nonneg h] at hu
    linarith only [hu]
  · refine ⟨s, -1, hs, Or.inr rfl, ?_⟩
    rw [distance_char hf s (Or.inr rfl)]
    rw [abs_of_nonpos h] at hu
    linarith only [hu]

end BooleanFourierAndSunflowers.Cube
