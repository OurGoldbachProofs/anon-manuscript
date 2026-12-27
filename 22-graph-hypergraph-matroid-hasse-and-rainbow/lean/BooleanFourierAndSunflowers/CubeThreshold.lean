module
public import BooleanFourierAndSunflowers.CubeBonami

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

theorem noise_chi (r : ℝ) (s : Index n) (x : Point n) :
    noise r (chi s) x = r^s.card * chi s x := by
  simp [noise, synth, coef_chi]

theorem noise_add (r : ℝ) (f g : Signal n) (x : Point n) :
    noise r (fun y => f y + g y) x = noise r f x + noise r g x := by
  simp only [noise, synth, coef_add, mul_add, add_mul, sum_add_distrib]

theorem noise_scale (r t : ℝ) (f : Signal n) (x : Point n) :
    noise r (fun y => t * f y) x = t * noise r f x := by
  simp only [noise, synth, coef_scale, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def line (i : Fin n) (t : ℝ) := fun x => chi ∅ x + t * chi {i} x
def pair (i j : Fin n) := fun x => chi {i} x + chi {j} x

theorem noise_line (i : Fin n) (r t : ℝ) : noise r (line i t) = line i (r*t) := by
  funext x
  unfold line
  rw [noise_add, noise_scale, noise_chi, noise_chi]
  simp
  ring

theorem line_mass (i : Fin n) (t : ℝ) : mass (line i t) = 1 + t^2 := by
  have hz := orthogonal (∅ : Index n) {i}
  simp at hz
  have he : mass (line i t) = avg (fun x => (1+t^2) + (2*t)*chi {i} x) := by
    apply avg_congr
    intro x
    simp only [line, chi_empty]
    linarith only [congrArg (· * t^2) (chi_sq {i} x)]
  rw [he, avg_add, avg_const, avg_scale, hz]
  ring

theorem fourth_char (s : Index n) (t : ℝ) :
    fourth (fun x => t * chi s x) = t^4 := by
  rw [← avg_const (n := n) (t^4)]
  apply avg_congr
  intro x
  rw [mul_pow, show chi s x ^ 4 = 1 from by
    rw [show 4 = 2 * 2 from rfl, pow_mul, chi_sq, one_pow], mul_one]

theorem fourth_unit (s : Index n) : fourth (chi s) = 1 := by
  simpa using fourth_char s 1

theorem line_fourth (i : Fin n) (t : ℝ) :
    fourth (line i t) = 1 + 6*t^2 + t^4 := by
  unfold line
  rw [fourth_split i (chi ∅) (fun x => t * chi {i} x)
    (by simp) (by intro x; simp [chi_flip]), fourth_unit, fourth_char]
  simp [mul_pow, avg_const]

theorem pair_mass (i j : Fin n) (h : i ≠ j) : mass (pair i j) = 2 := by
  have hz := orthogonal ({i} : Index n) {j}
  simp [h] at hz
  have he : mass (pair i j) = avg (fun x => 2 + 2*(chi {i} x * chi {j} x)) := by
    apply avg_congr
    intro x
    simp only [pair]
    linarith only [chi_sq {i} x, chi_sq {j} x]
  rw [he, avg_add, avg_const, avg_scale, hz]
  ring

theorem pair_fourth (i j : Fin n) (h : i ≠ j) :
    fourth (pair i j) = 8 := by
  unfold pair
  rw [fourth_split j (chi {i}) (chi {j}) (by intro x; simp [chi_flip, Ne.symm h])
    (by intro x; simp [chi_flip]), fourth_unit, fourth_unit]
  norm_num [avg_const]

theorem pair_noise_fourth (i j : Fin n) (h : i ≠ j) (r : ℝ) :
    fourth (noise r (pair i j)) = 8 * r^4 := by
  have he : noise r (pair i j) = fun x => r * pair i j x := by
    funext x
    unfold pair
    rw [noise_add, noise_chi, noise_chi]
    simp [mul_add]
  rw [he, fourth]
  simp only [mul_pow, avg_scale]
  rw [← fourth, pair_fourth i j h, mul_comm]


def ratio (r : ℝ) (f : Signal n) := fourth (noise r f) / (mass f)^2

theorem two_tests (i j : Fin n) (h : i ≠ j) {r : ℝ} :
    ratio r (line i 1) = (1 + 6*r^2 + (r^2)^2)/4 ∧
    ratio r (pair i j) = 2*(r^2)^2 := by
  unfold ratio
  rw [noise_line, line_fourth, line_mass, pair_noise_fourth i j h, pair_mass i j h]
  constructor <;> ring

theorem threshold_tests (i j : Fin n) (h : i ≠ j) :
    ratio threshold (line i 1) = 7/9 ∧ ratio threshold (pair i j) = 2/9 := by
  rw [(two_tests i j h).1, (two_tests i j h).2, radius]
  norm_num

theorem above_tests (i j : Fin n) (h : i ≠ j) :
    threshold < 3/5 ∧ ratio (3/5) (line i 1) = 514/625 ∧
    ratio (3/5) (pair i j) = 162/625 := by
  rw [(two_tests i j h).1, (two_tests i j h).2]
  norm_num
  nlinarith only [radius]

theorem constant_equal (r : ℝ) :
    fourth (noise r (chi (∅ : Index n))) = (mass (chi (∅ : Index n)))^2 := by
  have he : noise r (chi (∅ : Index n)) = chi ∅ := by funext x; simp [noise_chi]
  rw [he, fourth_unit]
  simp [mass, avg_const]

theorem sharp (i : Fin n) {r : ℝ} (hr : 1 < 3*r^2) :
    ∃ t : ℝ, 0 < t ∧ (mass (line i t))^2 < fourth (noise r (line i t)) := by
  let t := Real.sqrt (3*r^2-1)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith only [hr])
  have hs : t^2 = 3*r^2-1 := Real.sq_sqrt (by linarith only [hr])
  refine ⟨t, ht, ?_⟩
  rw [line_mass, noise_line, line_fourth]
  have hid : 1 + 6*(r*t)^2 + (r*t)^4 - (1+t^2)^2 = t^4 * (1+r^4) := by
    linarith only [congrArg (· * t^2) hs]
  exact sub_pos.mp (hid.symm ▸ (show 0 < t^4 * (1+r^4) by positivity) :
    0 < 1 + 6*(r*t)^2 + (r*t)^4 - (1+t^2)^2)

theorem sharp_norm (i : Fin n) {r : ℝ} (hr : 1 / Real.sqrt 3 < r) :
    ∃ f : Signal n, norm2 f < norm4 (noise r f) := by
  have h₁ : 0 < threshold := by unfold threshold; positivity
  change threshold < r at hr
  obtain ⟨t, _, h⟩ := sharp i (r := r) (by nlinarith only [hr, h₁, radius])
  refine ⟨line i t, ?_⟩
  unfold norm2 norm4
  exact Real.sqrt_lt_sqrt (mass_nn _) (Real.lt_sqrt_of_sq_lt h)

theorem exact_region (i : Fin n) (r : ℝ) :
    (∀ f : Signal n, fourth (noise r f) ≤ mass f ^ 2) ↔ 3*r^2 ≤ 1 := by
  refine ⟨fun h => le_of_not_gt fun hr => ?_, contract⟩
  obtain ⟨t, _, hv⟩ := sharp i hr
  exact hv.not_ge (h (line i t))

end BooleanFourierAndSunflowers.Cube
