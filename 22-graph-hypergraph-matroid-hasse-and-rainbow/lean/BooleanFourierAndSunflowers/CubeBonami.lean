module
public import BooleanFourierAndSunflowers.CubeTransform

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

/-- Exact even terms after averaging over one sign. -/
theorem fourth_split (i : Fin n) (g h : Signal n)
    (hg : ∀ x, g (flip i x) = g x) (hh : ∀ x, h (flip i x) = -h x) :
    fourth (fun x => g x + h x) =
      fourth g + 6 * avg (fun x => g x ^ 2 * h x ^ 2) + fourth h := by
  have he : avg (fun x => (g x + h x)^4 + (g (flip i x) + h (flip i x))^4) =
      avg (fun x => 2 * (g x^4 + 6 * (g x^2 * h x^2) + h x^4)) := by
    apply avg_congr
    intro x
    rw [hg, hh]
    ring
  rw [avg_add, avg_flip i (fun x => (g x + h x)^4), avg_scale, avg_add,
      avg_add, avg_scale] at he
  unfold fourth
  linarith only [he]

theorem fourth_step (i : Fin n) (g h : Signal n)
    (hg : ∀ x, g (flip i x) = g x) (hh : ∀ x, h (flip i x) = -h x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : fourth g ≤ a^2) (h₂ : fourth h ≤ b^2) :
    fourth (fun x => g x + h x) + 8*b^2 ≤ (a + 3*b)^2 := by
  have hs := avg_cs (fun x => g x^2) (fun x => h x^2)
  have sqfour (f : Signal n) : mass (fun x => f x^2) = fourth f := by
    simp only [mass, fourth, ← pow_mul]
  rw [sqfour, sqfour] at hs
  have hprod := mul_le_mul h₁ h₂ (show 0 ≤ fourth h from avg_nn fun _ => by positivity)
    (sq_nonneg _)
  rw [← mul_pow] at hprod
  have hu := le_of_sq_le_sq (hs.trans hprod) (mul_nonneg ha hb)
  rw [fourth_split i g h hg hh]
  linarith only [hu, h₁, h₂]

theorem sum_sections {i : Fin n} {s : Index n} (hi : i ∉ s) (u : Index n → ℝ) :
    (∑ t ∈ (insert i s).powerset, u t) =
      (∑ t ∈ s.powerset, u t) + ∑ t ∈ s.powerset, u (insert i t) := by
  have hm (t) (ht : t ∈ s.powerset) : i ∉ t := fun h => hi (mem_powerset.mp ht h)
  rw [powerset_insert, sum_union, sum_image]
  · intro a ha b hb eq
    have e := congrArg (fun t : Index n => t.erase i) eq
    simpa [erase_insert (hm a ha), erase_insert (hm b hb)] using e
  · refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    exact hm _ ht (mem_insert_self ..)

def series (s : Index n) (a : Index n → ℝ) (x : Point n) :=
  ∑ t ∈ s.powerset, a t * chi t x

def weighted (s : Index n) (a : Index n → ℝ) :=
  ∑ t ∈ s.powerset, 3^t.card * (a t)^2

theorem weighted_nn (s : Index n) (a : Index n → ℝ) : 0 ≤ weighted s a :=
  sum_nonneg fun _ _ => by positivity

theorem insert_deficit {s : Index n} {i : Fin n} (hi : i ∉ s)
    (ih : ∀ c, fourth (series s c) ≤ (weighted s c)^2) (a : Index n → ℝ) :
    fourth (series (insert i s) a) + 8*(weighted s (fun t => a (insert i t)))^2 ≤
      (weighted (insert i s) a)^2 := by
  let b := fun t : Index n => a (insert i t)
  let h := fun x => sign (x i) * series s b x
  have fixed (c : Index n → ℝ) (x : Point n) :
      series s c (flip i x) = series s c x := by
    exact sum_congr rfl fun t ht => by
      rw [chi_flip, ite_eq_right (show i ∉ t from fun ht' => hi (mem_powerset.mp ht ht'))]
  have he : series (insert i s) a = fun x => series s a x + h x := by
    funext x
    unfold h series
    rw [sum_sections hi, mul_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun ht' => hi (mem_powerset.mp ht ht')
    unfold b chi
    rw [prod_insert hit]
    ring
  have hw : weighted (insert i s) a = weighted s a + 3 * weighted s b := by
    unfold weighted
    rw [sum_sections hi, mul_sum]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun ht' => hi (mem_powerset.mp ht ht')
    rw [card_insert_of_notMem hit, pow_succ]
    unfold b
    ring
  have anti (x : Point n) : h (flip i x) = -h x := by
    unfold h
    rw [fixed]
    cases hx : x i <;> simp [flip, sign, hx]
  have hfour : fourth h = fourth (series s b) := by
    apply avg_congr
    intro x
    cases hx : x i <;> simp [h, sign, hx]
    ring
  rw [he, hw]
  exact fourth_step i _ h (fixed a) anti (weighted_nn _ _) (weighted_nn _ _)
    (ih a) (hfour.le.trans (ih b))

theorem bonami_series (s : Index n) (a : Index n → ℝ) :
    fourth (series s a) ≤ (weighted s a)^2 := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp [series, weighted, fourth, avg_const]
    exact le_of_eq (by ring)
  | @insert i s hi ih =>
    exact (le_add_of_nonneg_right (by positivity)).trans (insert_deficit hi ih a)

theorem bonami (a : Index n → ℝ) :
    fourth (synth a) ≤ (∑ t, 3^t.card * (a t)^2)^2 := by
  have eq : series univ a = synth a := by funext x; simp [series, synth]
  simpa [eq, weighted] using bonami_series univ a


def Low (d : ℕ) (f : Signal n) := ∀ t, d < t.card → coef f t = 0

theorem low_fourth {d : ℕ} {f : Signal n} (hf : Low d f) :
    fourth f ≤ (3^d * mass f)^2 := by
  have h := bonami (coef f)
  rw [expansion] at h
  refine h.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ?_ _)
  rw [parseval, mul_sum]
  apply sum_le_sum
  intro t _
  rcases le_or_gt t.card d with ht | ht
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (sq_nonneg _)
  · simp [hf t ht]

theorem contract {r : ℝ} (hr : 3*r^2 ≤ 1) (f : Signal n) :
    fourth (noise r f) ≤ (mass f)^2 := by
  refine (bonami _).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ?_ _)
  rw [parseval]
  refine sum_le_sum fun t _ => ?_
  rw [mul_pow]
  rw [← mul_assoc, ← pow_mul, mul_comm t.card, pow_mul, ← mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) hr)

def threshold : ℝ := 1 / Real.sqrt 3

theorem radius : threshold ^ 2 = 1 / 3 := by
  rw [threshold, div_pow, Real.sq_sqrt (by norm_num), one_pow]

theorem bonami_beckner {r : ℝ} (hr : |r| ≤ 1 / Real.sqrt 3) (f : Signal n) :
    fourth (noise r f) ≤ (mass f)^2 := by
  apply contract
  have he := pow_le_pow_left₀ (abs_nonneg _) (show |r| ≤ threshold from hr) 2
  rw [sq_abs, radius] at he
  linarith only [he]

def norm2 (f : Signal n) := Real.sqrt (mass f)
def norm4 (f : Signal n) := Real.sqrt (Real.sqrt (fourth f))

theorem norm4_le {f : Signal n} {b : ℝ} (hb : 0 ≤ b) (h : fourth f ≤ b^2) :
    norm4 f ≤ Real.sqrt b :=
  Real.sqrt_le_sqrt (Real.sqrt_le_iff.mpr ⟨hb,h⟩)

theorem degree_bound {d : ℕ} {f : Signal n} (h : Low d f) :
    norm4 f ≤ Real.sqrt 3 ^ d * norm2 f := by
  have hu := norm4_le (mul_nonneg (show 0 ≤ (3:ℝ)^d by positivity) (mass_nn f)) (low_fourth h)
  rw [Real.sqrt_mul (by positivity)] at hu
  have eq : Real.sqrt ((3:ℝ)^d) = Real.sqrt 3 ^ d := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num), mul_comm]
  rwa [eq] at hu

theorem contract_norm {r : ℝ} (hr : |r| ≤ 1 / Real.sqrt 3) (f : Signal n) :
    norm4 (noise r f) ≤ norm2 f :=
  norm4_le (mass_nn _) (bonami_beckner hr _)

end BooleanFourierAndSunflowers.Cube
