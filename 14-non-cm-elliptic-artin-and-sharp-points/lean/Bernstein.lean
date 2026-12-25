import Mathlib
import CertData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Bernstein
open CertData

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

theorem segment (a b : ℤ) (p : Pol) (h : green (chart [a,b] [1,1] p) = true)
    (x : ℝ) (l : a ≤ x) (r : x < b) : 0 < ev x p := by
  let t := (x-a)/(b-x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r.le)
  have hv : 0 < ev t [1,1] := by simp [ev]; positivity
  have eq : ev t [a,b] / ev t [1,1] = x := by
    simp [ev]
    rw [div_eq_iff (by positivity)]
    dsimp [t]
    field_simp
    ring
  exact eq ▸ chart_pos [a,b] [1,1] p h t ht hv

theorem ray (a : ℤ) (p : Pol) (h : green (chart [a,1] [1,0] p) = true)
    (x : ℝ) (l : a ≤ x) : 0 < ev x p := by
  have h' := chart_pos [a,1] [1,0] p h (x-a) (sub_nonneg.mpr l) (by simp [ev])
  simpa [ev] using h'

-- Recursively subdivide the compactification x ↦ x/(1+x).
inductive Cover (p : Pol) : ℤ → Prop
  | last (a : ℤ) (h : green (chart [a,1] [1,0] p) = true) : Cover p a
  | split (a b : ℤ) (h : green (chart [a,b] [1,1] p) = true) (tail : Cover p b) : Cover p a

theorem compactified {p : Pol} {a : ℤ} (h : Cover p a) (x : ℝ) (l : a ≤ x) :
    0 < ev x p := by
  induction h with
  | last a ha => exact ray a p ha x l
  | split a b hab _ ih =>
    rcases lt_or_ge x b with r | r
    · exact segment a b p hab x l r
    · exact ih r

-- Arbitrary rational subdivisions may use non-unit homogeneous denominators.
theorem subdivision (p : Pol) (charts : Set (Pol × Pol))
    (hc : ∀ x : ℝ, 0 ≤ x → ∃ z ∈ charts, ∃ t : ℝ,
      0 ≤ t ∧ 0 < ev t z.2 ∧ ev t z.1 / ev t z.2 = x)
    (hg : ∀ z ∈ charts, green (chart z.1 z.2 p) = true) (x : ℝ) (hx : 0 ≤ x) :
    0 < ev x p := by
  obtain ⟨z,hz,t,ht,hv,rfl⟩ := hc x hx
  exact chart_pos _ _ _ (hg z hz) t ht hv

end Bernstein

#print axioms Bernstein.add
#print axioms Bernstein.scale
#print axioms Bernstein.mul
#print axioms Bernstein.power
#print axioms Bernstein.nonneg
#print axioms Bernstein.green_pos
#print axioms Bernstein.chart_eval
#print axioms Bernstein.chart_pos
#print axioms Bernstein.segment
#print axioms Bernstein.ray
#print axioms Bernstein.compactified
#print axioms Bernstein.subdivision
