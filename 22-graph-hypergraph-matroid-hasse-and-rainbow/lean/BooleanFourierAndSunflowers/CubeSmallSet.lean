module
public import BooleanFourierAndSunflowers.CubeInfluence

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

def norm1 (f : Signal n) := avg fun x => |f x|

theorem norm1_nn (f : Signal n) : 0 ≤ norm1 f := avg_nn fun _ => abs_nonneg _

theorem mixed_pair (f g : Signal n) {c : ℝ}
    (hc : 0 ≤ c) (hg : fourth g ≤ c^2) (h : 0 ≤ avg fun x => f x * g x) :
    (avg fun x => f x * g x)^2 ≤ norm1 f * norm2 f * c := by
  have hm := mass_nn f
  have hu : avg (fun x => f x * g x) ≤
      avg (fun x => Real.sqrt |f x| * (Real.sqrt |f x| * |g x|)) := by
    apply avg_mono
    intro x
    rw [← mul_assoc, ← sq, Real.sq_sqrt (abs_nonneg _), ← abs_mul]
    exact le_abs_self _
  have ha : mass (fun x => Real.sqrt |f x|) = norm1 f :=
    avg_congr fun _ => Real.sq_sqrt (abs_nonneg _)
  have hb : mass (fun x => Real.sqrt |f x| * |g x|) = avg (fun x => |f x| * g x ^ 2) :=
    avg_congr fun _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have h₁ := (pow_le_pow_left₀ h hu 2).trans (avg_cs _ _)
  rw [ha,hb] at h₁
  have h₂ := avg_cs (fun x => |f x|) (fun x => g x ^ 2)
  rw [show mass (fun x => |f x|) = mass f from avg_congr fun _ => sq_abs _,
    show mass (fun x => g x ^ 2) = fourth g from avg_congr fun _ => by ring] at h₂
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (norm1_nn _))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hc)
  rw [mul_pow, Real.sq_sqrt hm]
  exact h₂.trans (mul_le_mul_of_nonneg_left hg hm)

theorem small_expansion {r : ℝ} (hr : 3*r^2 ≤ 1) (f : Signal n) :
    mass (noise r f) ≤ norm1 f * norm2 f := by
  have he : avg (fun x => f x * noise r (noise r f) x) = mass (noise r f) :=
    (avg_congr fun _ => mul_comm _ _).trans (dual_pair r f)
  have h := mixed_pair f _ (mass_nn _) (contract hr (noise r f)) ((mass_nn _).trans he.ge)
  rw [he, sq] at h
  rcases (mass_nn (noise r f)).eq_or_lt with hz|hz
  · exact hz.ge.trans (mul_nonneg (norm1_nn _) (Real.sqrt_nonneg _))
  exact le_of_mul_le_mul_right h hz

theorem low_l1 {f : Signal n} {d : ℕ} (hf : Low d f) :
    norm2 f ≤ 3^d * norm1 f := by
  have hm := mass_nn f
  have h₁ : 0 ≤ norm2 f := Real.sqrt_nonneg _
  have he : avg (fun x => f x * f x) = mass f := avg_congr fun _ => (sq _).symm
  have h := mixed_pair f f (by positivity) (low_fourth hf) (hm.trans he.ge)
  rw [he] at h
  have hs : norm2 f ^ 2 = mass f := Real.sq_sqrt hm
  rcases h₁.eq_or_lt with hz|hz
  · rw [← hz]
    exact mul_nonneg (by positivity) (norm1_nn _)
  apply le_of_mul_le_mul_right _ (pow_pos hz 3)
  rw [← hs] at h
  linarith only [h]

theorem low_variance {f : Signal n} {d : ℕ} (hf : Low d f) :
    variance f ≤ (3^d * norm1 f)^2 - (avg f)^2 := by
  unfold variance
  gcongr
  have hu := pow_le_pow_left₀ (show 0 ≤ norm2 f from Real.sqrt_nonneg _) (low_l1 hf) 2
  rwa [norm2, Real.sq_sqrt (mass_nn _)] at hu

def level (k : ℕ) (f : Signal n) := synth fun s => if s.card = k then coef f s else 0

theorem level_mass (k : ℕ) (f : Signal n) :
    mass (level k f) = ∑ s : Index n with s.card = k, coef f s ^ 2 := by
  rw [level, mass_synth, sum_filter]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp

theorem indicator_level (k : ℕ) {f : Signal n} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    norm2 (level k f)^2 ≤ 3^k * (avg f * Real.sqrt (avg f)) := by
  rw [norm2, Real.sq_sqrt (mass_nn _), level_mass]
  exact small_set hf k

theorem influence_noise {f : Signal n} (hf : Signed f) (i : Fin n) :
    norm2 (noise threshold (diff i f))^2 ≤ inf f i ^ ((3:ℝ)/2) := by
  have he : norm1 (diff i f) = inf f i := by
    apply avg_congr
    intro x
    rcases diff_values hf i x with e|e|e <;> norm_num [e]
  have h := small_expansion (r := threshold) (by rw [radius]; norm_num) (diff i f)
  rw [he,norm2,Real.sqrt_eq_rpow] at h
  rw [norm2, Real.sq_sqrt (mass_nn _), show (3:ℝ)/2 = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg (show 0 ≤ inf f i from mass_nn _) (by norm_num) (by norm_num),
    Real.rpow_one]
  exact h

end BooleanFourierAndSunflowers.Cube
