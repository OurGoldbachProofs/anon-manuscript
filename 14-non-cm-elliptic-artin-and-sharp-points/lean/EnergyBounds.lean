import Mathlib
import EnergyData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 8000

namespace EnergyBounds
open EnergyData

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

theorem interval0A0 (x : ℝ) (ha : 0 ≤ 10000*x) (hb : 10000*x < 40900) :
    0 < ev x (weighted base0A false 0 0 306802537053596311093248) := by
  exact cells _ _ _ cells0A0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval0A1 (x : ℝ) (ha : 40900 ≤ 10000*x) :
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

theorem interval1B0 (x : ℝ) (ha : 0 ≤ 10000*x) (hb : 10000*x < 38000) :
    0 < ev x (weighted base1B true 0 0 320772130854364250112000) := by
  exact cells _ _ _ cells1B0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval1B1 (x : ℝ) (ha : 38000 ≤ 10000*x) :
    0 < ev x base1B := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells1B1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end1B _ h

theorem interval2A0 (x : ℝ) (ha : 40900 ≤ 10000*x) (hb : 10000*x < 60123) :
    0 < ev x (weighted base2A false 100 39698287458815769051136 0) := by
  exact cells _ _ _ cells2A0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2A1 (x : ℝ) (ha : 60123 ≤ 10000*x) (hb : 10000*x < 65440) :
    0 < ev x (weighted base2A false 73 39698287458815769051136 0) := by
  exact cells _ _ _ cells2A1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2A2 (x : ℝ) (ha : 65440 ≤ 10000*x) (hb : 10000*x < 69530) :
    0 < ev x (weighted base2A false 48 39698287458815769051136 0) := by
  exact cells _ _ _ cells2A2 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2A3 (x : ℝ) (ha : 69530 ≤ 10000*x) (hb : 10000*x < 72802) :
    0 < ev x (weighted base2A false 29 39698287458815769051136 0) := by
  exact cells _ _ _ cells2A3 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2A4 (x : ℝ) (ha : 72802 ≤ 10000*x) :
    0 < ev x base2A := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells2A4 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end2A _ h

theorem interval2B0 (x : ℝ) (ha : 38000 ≤ 10000*x) (hb : 10000*x < 55860) :
    0 < ev x (weighted base2B true 100 12197517645844150484992 0) := by
  exact cells _ _ _ cells2B0 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2B1 (x : ℝ) (ha : 55860 ≤ 10000*x) (hb : 10000*x < 60800) :
    0 < ev x (weighted base2B true 73 12197517645844150484992 0) := by
  exact cells _ _ _ cells2B1 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2B2 (x : ℝ) (ha : 60800 ≤ 10000*x) (hb : 10000*x < 64600) :
    0 < ev x (weighted base2B true 48 12197517645844150484992 0) := by
  exact cells _ _ _ cells2B2 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2B3 (x : ℝ) (ha : 64600 ≤ 10000*x) (hb : 10000*x < 67640) :
    0 < ev x (weighted base2B true 29 12197517645844150484992 0) := by
  exact cells _ _ _ cells2B3 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact hb)

theorem interval2B4 (x : ℝ) (ha : 67640 ≤ 10000*x) :
    0 < ev x base2B := by
  rcases lt_or_ge (10000*x) 550000 with h|h
  · exact cells _ _ _ cells2B4 x (by norm_num; linarith only [ha]) (by norm_num [endpoint]; exact h)
  · exact ray _ end2B _ h


end EnergyBounds

#print axioms EnergyBounds.add
#print axioms EnergyBounds.scale
#print axioms EnergyBounds.mul
#print axioms EnergyBounds.power
#print axioms EnergyBounds.nonneg
#print axioms EnergyBounds.green_pos
#print axioms EnergyBounds.chart_eval
#print axioms EnergyBounds.chart_pos
#print axioms EnergyBounds.segment
#print axioms EnergyBounds.cells
#print axioms EnergyBounds.ray
#print axioms EnergyBounds.interval0A0
#print axioms EnergyBounds.interval0A1
#print axioms EnergyBounds.interval0B0
#print axioms EnergyBounds.interval1A0
#print axioms EnergyBounds.interval1B0
#print axioms EnergyBounds.interval1B1
#print axioms EnergyBounds.interval2A0
#print axioms EnergyBounds.interval2A1
#print axioms EnergyBounds.interval2A2
#print axioms EnergyBounds.interval2A3
#print axioms EnergyBounds.interval2A4
#print axioms EnergyBounds.interval2B0
#print axioms EnergyBounds.interval2B1
#print axioms EnergyBounds.interval2B2
#print axioms EnergyBounds.interval2B3
#print axioms EnergyBounds.interval2B4
