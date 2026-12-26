import Mathlib
import RadialCheck

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8000

namespace PositiveChart
open RadialCheck

noncomputable def ev (x : ℝ) : Pol → ℝ
  | [] => 0
  | a::u => a + x*ev x u

theorem add (x : ℝ) (u v : Pol) : ev x (addP u v) = ev x u + ev x v := by
  induction u generalizing v with
  | nil => simp [addP, ev]
  | cons a u ih =>
    cases v with
    | nil => simp [addP, ev]
    | cons b v => simp only [addP, ev, ih, Int.cast_add]; ring

theorem scale (x : ℝ) (a : ℤ) (u : Pol) : ev x (scaleP a u) = a*ev x u := by
  induction u with
  | nil => simp [scaleP, ev]
  | cons b u ih =>
    change ev x (a*b :: scaleP a u) = _
    rw [ev, ih, ev, Int.cast_mul]
    ring

theorem mul (x : ℝ) (u v : Pol) : ev x (mulP u v) = ev x u * ev x v := by
  induction u with
  | nil => simp [mulP, ev]
  | cons a u ih =>
    rw [mulP, add, scale, ev, ih, ev, Int.cast_zero]
    ring

theorem power (x : ℝ) (u : Pol) (n : ℕ) : ev x (powerP u n) = ev x u ^ n := by
  induction n with
  | zero => simp [powerP, ev]
  | succ n ih => rw [powerP, mul, ih, pow_succ']

theorem nonneg (x : ℝ) (hx : 0 ≤ x) (u : Pol) (h : ∀ a ∈ u, (0 : ℤ) ≤ a) :
    0 ≤ ev x u := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    rw [ev]
    exact add_nonneg (by exact_mod_cast h a (by simp))
      (mul_nonneg hx (ih (fun b hb => h b (List.mem_cons_of_mem a hb))))

theorem green_pos (x : ℝ) (hx : 0 ≤ x) (u : Pol) (h : green u = true) : 0 < ev x u := by
  cases u with
  | nil => simp [green] at h
  | cons a u =>
    simp [green, List.all_eq_true] at h
    rw [ev]
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr h.1) (mul_nonneg hx (nonneg x hx u h.2))

-- Unnormalised homogeneous Bernstein coefficients on any projective chart.
theorem chart_eval (u v : Pol) (t : ℝ) (h : 0 < ev t v) (p : Pol) :
    ev t (chart u v p) = ev t v ^ (p.length-1) * ev (ev t u / ev t v) p := by
  induction p with
  | nil => simp [chart, ev]
  | cons a p ih =>
    cases p with
    | nil => simp [chart, ev]
    | cons b q =>
      rw [chart, add, scale, power, mul, ih]
      simp only [List.length_cons, Nat.add_sub_cancel, ev]
      rw [pow_succ (ev t v)]
      field_simp

theorem chart_pos (u v p : Pol) (hg : green (chart u v p) = true) (t : ℝ)
    (ht : 0 ≤ t) (hv : 0 < ev t v) : 0 < ev (ev t u / ev t v) p := by
  have hr := green_pos t ht _ hg
  rw [chart_eval u v t hv p] at hr
  exact pos_of_mul_pos_right hr (by positivity)

theorem segment (p : Pol) (a b : ℤ) (x : ℝ)
    (h : green (chart [a,b] [10000,10000] p) = true)
    (ha : a ≤ 10000*x) (hb : 10000*x < b) : 0 < ev x p := by
  let t := (10000*x-a)/(b-10000*x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  have hp : 0 < ev t [10000,10000] := by simp [ev]; positivity
  have h1 : 0 < (b:ℝ)-10000*x := by linarith
  have he : ev t [a,b] / ev t [10000,10000] = x := by
    rw [div_eq_iff hp.ne']
    simp [ev,t]
    field_simp
    ring
  exact he ▸ chart_pos _ _ _ h t ht hp

def endpoint (a : ℤ) : Pol → ℤ
  | [] => a
  | b::u => endpoint b u

theorem cells (p : Pol) (a : ℤ) (u : Pol) (h : cover p a u = true)
    (x : ℝ) (ha : a ≤ 10000*x) (hb : 10000*x < endpoint a u) : 0 < ev x p := by
  induction u generalizing a with
  | nil => exact False.elim ((not_lt.mpr ha) hb)
  | cons b u ih =>
    simp only [cover, Bool.and_eq_true] at h
    rcases lt_or_ge (10000*x) b with ht | ht
    · exact segment p a b x h.1.2 ha ht
    · exact ih b h.2 ht hb

theorem ray (p : Pol) (h : green (chart [55,1] [1,0] p) = true)
    (x : ℝ) (hx : 550000 ≤ 10000*x) : 0 < ev x p := by
  have hr := chart_pos _ _ _ h (x-55) (by linarith) (by norm_num [ev])
  have he : ev (x-55) [55,1] / ev (x-55) [1,0] = x := by simp [ev]
  rw [he] at hr
  exact hr

theorem interval0A0 (x : ℝ) (ha : 0 ≤ 10000*x) (hb : 10000*x < 38900) :
    0 < ev x (weighted base0A false 0 0 507463445971270182633472) := by
  exact cells _ _ _ cells0A0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval0A1 (x : ℝ) (ha : 38900 ≤ 10000*x) :
    0 < ev x base0A := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells0A1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end0A _ h

theorem interval0B0 (x : ℝ) (ha : 0 ≤ 10000*x) :
    0 < ev x base0B := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells0B0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end0B _ h

theorem interval1A0 (x : ℝ) (ha : 0 ≤ 10000*x) :
    0 < ev x base1A := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells1A0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end1A _ h

theorem interval1B0 (x : ℝ) (ha : 0 ≤ 10000*x) (hb : 10000*x < 36100) :
    0 < ev x (weighted base1B true 0 0 480536714908690743820288) := by
  exact cells _ _ _ cells1B0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval1B1 (x : ℝ) (ha : 36100 ≤ 10000*x) :
    0 < ev x base1B := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells1B1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end1B _ h

theorem interval2A0 (x : ℝ) (ha : 38900 ≤ 10000*x) (hb : 10000*x < 40800) :
    0 < ev x (weighted base2A false 389 0 297633704664018959990784) := by
  exact cells _ _ _ cells2A0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2A1A (x : ℝ) (ha : 40800 ≤ 10000*x) (hb : 10000*x < 54675) :
    0 < ev x (weighted base2A false 389 0 0) := by
  exact cells _ _ _ cells2A1A x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2A1B (x : ℝ) (ha : 54675 ≤ 10000*x) (hb : 10000*x < 56987) :
    0 < ev x (weighted base2A false 389 0 0) := by
  exact cells _ _ _ cells2A1B x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2A1C (x : ℝ) (ha : 56987 ≤ 10000*x) (hb : 10000*x < 77800) :
    0 < ev x (weighted base2A false 389 0 0) := by
  exact cells _ _ _ cells2A1C x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2A2 (x : ℝ) (ha : 77800 ≤ 10000*x) :
    0 < ev x base2A := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells2A2 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end2A _ h

theorem interval2B0 (x : ℝ) (ha : 36100 ≤ 10000*x) (hb : 10000*x < 39700) :
    0 < ev x (weighted base2B true 361 0 201981677510198179135488) := by
  exact cells _ _ _ cells2B0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2B1A (x : ℝ) (ha : 39700 ≤ 10000*x) (hb : 10000*x < 51887) :
    0 < ev x (weighted base2B true 361 0 0) := by
  exact cells _ _ _ cells2B1A x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2B1B (x : ℝ) (ha : 51887 ≤ 10000*x) (hb : 10000*x < 54934) :
    0 < ev x (weighted base2B true 361 0 0) := by
  exact cells _ _ _ cells2B1B x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2B1C (x : ℝ) (ha : 54934 ≤ 10000*x) (hb : 10000*x < 72200) :
    0 < ev x (weighted base2B true 361 0 0) := by
  exact cells _ _ _ cells2B1C x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2B2 (x : ℝ) (ha : 72200 ≤ 10000*x) :
    0 < ev x base2B := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells2B2 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end2B _ h

theorem interval3A0 (x : ℝ) (ha : 38900 ≤ 10000*x) (hb : 10000*x < 40800) :
    0 < ev x (weighted base3A false 389 0 292334363160858530414592) := by
  exact cells _ _ _ cells3A0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval3A1A (x : ℝ) (ha : 40800 ≤ 10000*x) (hb : 10000*x < 54675) :
    0 < ev x (weighted base3A false 389 0 0) := by
  exact cells _ _ _ cells3A1A x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval3A1B (x : ℝ) (ha : 54675 ≤ 10000*x) (hb : 10000*x < 56987) :
    0 < ev x (weighted base3A false 389 0 0) := by
  exact cells _ _ _ cells3A1B x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval3A1C (x : ℝ) (ha : 56987 ≤ 10000*x) (hb : 10000*x < 77800) :
    0 < ev x (weighted base3A false 389 0 0) := by
  exact cells _ _ _ cells3A1C x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval3A2 (x : ℝ) (ha : 77800 ≤ 10000*x) :
    0 < ev x base3A := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells3A2 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end3A _ h

theorem interval3B0 (x : ℝ) (ha : 39700 ≤ 10000*x) (hb : 10000*x < 79400) :
    0 < ev x (weighted base3B true 397 33089588915601798070272 0) := by
  exact cells _ _ _ cells3B0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval3B1 (x : ℝ) (ha : 79400 ≤ 10000*x) :
    0 < ev x base3B := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells3B1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end3B _ h

theorem interval4A0A (x : ℝ) (ha : 40800 ≤ 10000*x) (hb : 10000*x < 53550) :
    0 < ev x (weighted base4A false 408 60194206617425422581760 0) := by
  exact cells _ _ _ cells4A0A x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval4A0B (x : ℝ) (ha : 53550 ≤ 10000*x) (hb : 10000*x < 61200) :
    0 < ev x (weighted base4A false 408 60194206617425422581760 0) := by
  exact cells _ _ _ cells4A0B x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval4A0C (x : ℝ) (ha : 61200 ≤ 10000*x) (hb : 10000*x < 81600) :
    0 < ev x (weighted base4A false 408 60194206617425422581760 0) := by
  exact cells _ _ _ cells4A0C x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval4A1 (x : ℝ) (ha : 81600 ≤ 10000*x) :
    0 < ev x base4A := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells4A1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end4A _ h

theorem interval4B0 (x : ℝ) (ha : 36100 ≤ 10000*x) (hb : 10000*x < 39700) :
    0 < ev x (weighted base4B true 361 0 166713544443485352886272) := by
  exact cells _ _ _ cells4B0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval4B1A (x : ℝ) (ha : 39700 ≤ 10000*x) (hb : 10000*x < 51887) :
    0 < ev x (weighted base4B true 361 0 0) := by
  exact cells _ _ _ cells4B1A x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval4B1B (x : ℝ) (ha : 51887 ≤ 10000*x) (hb : 10000*x < 54934) :
    0 < ev x (weighted base4B true 361 0 0) := by
  exact cells _ _ _ cells4B1B x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval4B1C (x : ℝ) (ha : 54934 ≤ 10000*x) (hb : 10000*x < 72200) :
    0 < ev x (weighted base4B true 361 0 0) := by
  exact cells _ _ _ cells4B1C x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval4B2 (x : ℝ) (ha : 72200 ≤ 10000*x) :
    0 < ev x base4B := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells4B2 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end4B _ h

theorem interval5A0A (x : ℝ) (ha : 40800 ≤ 10000*x) (hb : 10000*x < 53550) :
    0 < ev x (weighted base5A false 408 56493612379207173668864 0) := by
  exact cells _ _ _ cells5A0A x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval5A0B (x : ℝ) (ha : 53550 ≤ 10000*x) (hb : 10000*x < 61200) :
    0 < ev x (weighted base5A false 408 56493612379207173668864 0) := by
  exact cells _ _ _ cells5A0B x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval5A0C (x : ℝ) (ha : 61200 ≤ 10000*x) (hb : 10000*x < 76500) :
    0 < ev x (weighted base5A false 408 56493612379207173668864 0) := by
  exact cells _ _ _ cells5A0C x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval5A0D (x : ℝ) (ha : 76500 ≤ 10000*x) (hb : 10000*x < 81600) :
    0 < ev x (weighted base5A false 408 56493612379207173668864 0) := by
  exact cells _ _ _ cells5A0D x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval5A1 (x : ℝ) (ha : 81600 ≤ 10000*x) :
    0 < ev x base5A := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells5A1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end5A _ h

theorem interval5B0 (x : ℝ) (ha : 39700 ≤ 10000*x) (hb : 10000*x < 79400) :
    0 < ev x (weighted base5B true 397 28461689668198331318272 0) := by
  exact cells _ _ _ cells5B0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval5B1 (x : ℝ) (ha : 79400 ≤ 10000*x) :
    0 < ev x base5B := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells5B1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end5B _ h

end PositiveChart

#print axioms PositiveChart.add
#print axioms PositiveChart.scale
#print axioms PositiveChart.mul
#print axioms PositiveChart.power
#print axioms PositiveChart.nonneg
#print axioms PositiveChart.green_pos
#print axioms PositiveChart.chart_eval
#print axioms PositiveChart.chart_pos
#print axioms PositiveChart.segment
#print axioms PositiveChart.cells
#print axioms PositiveChart.ray
#print axioms PositiveChart.interval0A0
#print axioms PositiveChart.interval0A1
#print axioms PositiveChart.interval0B0
#print axioms PositiveChart.interval1A0
#print axioms PositiveChart.interval1B0
#print axioms PositiveChart.interval1B1
#print axioms PositiveChart.interval2A0
#print axioms PositiveChart.interval2A1A
#print axioms PositiveChart.interval2A1B
#print axioms PositiveChart.interval2A1C
#print axioms PositiveChart.interval2A2
#print axioms PositiveChart.interval2B0
#print axioms PositiveChart.interval2B1A
#print axioms PositiveChart.interval2B1B
#print axioms PositiveChart.interval2B1C
#print axioms PositiveChart.interval2B2
#print axioms PositiveChart.interval3A0
#print axioms PositiveChart.interval3A1A
#print axioms PositiveChart.interval3A1B
#print axioms PositiveChart.interval3A1C
#print axioms PositiveChart.interval3A2
#print axioms PositiveChart.interval3B0
#print axioms PositiveChart.interval3B1
#print axioms PositiveChart.interval4A0A
#print axioms PositiveChart.interval4A0B
#print axioms PositiveChart.interval4A0C
#print axioms PositiveChart.interval4A1
#print axioms PositiveChart.interval4B0
#print axioms PositiveChart.interval4B1A
#print axioms PositiveChart.interval4B1B
#print axioms PositiveChart.interval4B1C
#print axioms PositiveChart.interval4B2
#print axioms PositiveChart.interval5A0A
#print axioms PositiveChart.interval5A0B
#print axioms PositiveChart.interval5A0C
#print axioms PositiveChart.interval5A0D
#print axioms PositiveChart.interval5A1
#print axioms PositiveChart.interval5B0
#print axioms PositiveChart.interval5B1
