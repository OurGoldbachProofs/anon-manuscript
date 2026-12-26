import Mathlib
import ColourChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000

namespace ColourIntervals
open ColourChart

noncomputable def ev (x : ℝ) : Pol → ℝ
  | [] => 0
  | a::p => a+x*ev x p

theorem add (x : ℝ) (p q : Pol) : ev x (addP p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [ev,addP]
  | cons a p ih =>
    cases q with
    | nil => simp [ev,addP]
    | cons b q => simp only [ev,addP,Int.cast_add,ih]; ring

theorem scale (x : ℝ) (a : ℤ) (p : Pol) : ev x (scaleP a p) = a * ev x p := by
  induction p with
  | nil => simp [ev,scaleP]
  | cons b p ih =>
    change ev x (a*b :: scaleP a p) = _
    rw [ev,ih,ev,Int.cast_mul]
    ring

theorem linear (x : ℝ) (a b : ℤ) (p : Pol) :
    ev x (lin a b p) = (a+b*x)*ev x p := by
  rw [lin,add,scale,ev,scale,Int.cast_zero]
  ring

theorem horner (x : ℝ) (a b c d : ℤ) (p : Pol) (h : 0 < c+d*x) :
    ev x (twist a b c d p).2 = (c+d*x)^p.length ∧
    ev x (twist a b c d p).1 * (c+d*x) =
      (c+d*x)^p.length * ev ((a+b*x)/(c+d*x)) p := by
  induction p with
  | nil => simp [ev,twist]
  | cons e p ih =>
    simp only [twist,linear,ih.1,List.length_cons,add,scale,ev,pow_succ]
    constructor
    · ring
    · generalize ev (((a:ℝ)+b*x)/((c:ℝ)+d*x)) p = y at ih ⊢
      field_simp
      linear_combination (a+b*x) * ih.2

theorem nonneg (x : ℝ) (p : Pol) (hx : 0 ≤ x) (hp : green p = true) :
    0 ≤ ev x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [green,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact add_nonneg (by exact_mod_cast hp.1) (mul_nonneg hx (ih hp.2))

theorem fractional (x : ℝ) (a b c d : ℤ) (p : Pol) (hx : 0 ≤ x) (h : 0 < c+d*x)
    (hp : green (twist a b c d p).1 = true) : 0 ≤ ev ((a+b*x)/(c+d*x)) p := by
  have hh := mul_nonneg (nonneg x _ hx hp) h.le
  rw [(horner x a b c d p h).2] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

theorem segment (p : Pol) (a b : ℤ) (x : ℝ)
    (h : green (twist a b 10000 10000 p).1 = true)
    (ha : a ≤ 10000*x) (hb : 10000*x < b) : 0 ≤ ev x p := by
  let t := (10000*x-a)/(b-10000*x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  have hp : (0:ℝ) < (10000:ℤ)+(10000:ℤ)*t := by positivity
  have h1 : (0:ℝ) < b-10000*x := sub_pos.mpr hb
  have he : ((a:ℝ)+b*t)/((10000:ℤ)+(10000:ℤ)*t) = x := by
    rw [div_eq_iff hp.ne']
    unfold t
    push_cast
    field_simp
    ring
  exact he ▸ fractional _ _ _ _ _ _ ht hp h

def Holds (p : Pol) (a b : ℤ) : Prop :=
  ∀ x : ℝ, a ≤ 10000*x → (b = 0 ∨ 10000*x < b) → 0 ≤ ev x p

theorem cells (p : Pol) (a : ℤ) (u : Pol) (h : cover p a u = true)
    (x : ℝ) (ha : a ≤ 10000*x) (hb : 10000*x < endpoint a u) : 0 ≤ ev x p := by
  induction u generalizing a with
  | nil => exact False.elim ((not_lt.mpr ha) hb)
  | cons b u ih =>
    simp only [cover, Bool.and_eq_true] at h
    rcases lt_or_ge (10000*x) b with ht | ht
    · exact segment p a b x h.1.2 ha ht
    · exact ih b h.2 ht hb

theorem bounded {p : Pol} {a : ℤ} {u : Pol} (h : cover p a u = true)
    (he : endpoint a u ≠ 0) : Holds p a (endpoint a u) :=
  fun x ha hb => cells _ _ _ h x ha (hb.resolve_left he)

theorem ray {p : Pol} (h : green (twist 60 1 1 0 p).1 = true) :
    Holds p 600000 0 := by
  intro x hx _
  have hr := fractional (x-60) 60 1 1 0 p (by push_cast at hx; linarith) (by norm_num) h
  simpa using hr

end ColourIntervals
#print axioms ColourIntervals.add
#print axioms ColourIntervals.scale
#print axioms ColourIntervals.linear
#print axioms ColourIntervals.horner
#print axioms ColourIntervals.nonneg
#print axioms ColourIntervals.fractional
#print axioms ColourIntervals.segment
#print axioms ColourIntervals.cells
#print axioms ColourIntervals.bounded
#print axioms ColourIntervals.ray
