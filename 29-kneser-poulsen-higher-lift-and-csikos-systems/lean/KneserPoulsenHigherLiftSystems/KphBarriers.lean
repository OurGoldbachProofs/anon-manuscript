import KneserPoulsenHigherLiftSystems.KphDifference
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

namespace Barrier

theorem log_concavity {a : ℝ} (ha : 0 ≤ a) :
    ConcaveOn ℝ (Set.Ioi 0) (fun x => Real.log (jet 1 a x)) := by
  apply (strictConcaveOn_log_Ioi.concaveOn.smul ha).congr
  intro x hx
  simp only [smul_eq_mul,jet,one_mul,Real.log_rpow hx]

theorem root_concavity {a n : ℝ} (ha : 0 < a) (hn : a < n) :
    ConcaveOn ℝ (Set.Ici 0) (fun x => (jet 1 a x)^(1/n:ℝ)) := by
  have hp := ha.trans hn
  apply (Real.strictConcaveOn_rpow (div_pos ha hp) (by rwa [div_lt_one hp])).concaveOn.congr
  intro x hx
  simp only [jet,one_mul,← Real.rpow_mul hx]
  rw [mul_one_div]

theorem two_shapes :
    (ConcaveOn ℝ (Set.Ioi 0) fun x => Real.log (jet 1 (3/2) x)) ∧
    (ConcaveOn ℝ (Set.Ici 0) fun x => (jet 1 (3/2) x)^(1/8:ℝ)) ∧
    step 1 (step 1 (step 1 (jet 1 (3/2)))) 4 < 0 :=
  ⟨log_concavity (by norm_num),root_concavity (by norm_num) (by norm_num),
    six_strict (by norm_num) (by norm_num)⟩

/-- Two positive four-atom profiles have the same mass. Every positive integer
moment increases, yet the concave truncated integral also strictly increases. -/
def old (f : ℝ → ℝ) := 2*f 2 + 2*f (1/10)
def new (f : ℝ → ℝ) := f 3 + 3*f (2/5)

theorem equal_mass : old id = new id := by norm_num [old,new]

theorem moments (n : ℕ) : old (fun x => x^n) ≤ new (fun x => x^n) := by
  match n with
  | 0 | 1 => norm_num [old,new]
  | k+2 =>
    have h (j : ℕ) : 2*(2:ℝ)^(j+2) + 2*(1/10:ℝ)^(j+2) ≤ 3^(j+2) := by
      induction j with
      | zero => norm_num
      | succ i ih =>
        rw [show i.succ+2 = i+2+1 by omega,pow_succ _ (i+2),pow_succ _ (i+2),pow_succ _ (i+2)]
        have hh : (0:ℝ) ≤ (1/10)^(i+2) := by positivity
        have hu : (0:ℝ) ≤ 2^(i+2) := by positivity
        linarith only [hh,hu,ih]
    exact (h k).trans (le_add_of_nonneg_right (by positivity))

theorem truncated : old (fun x => min x (1/4)) < new (fun x => min x (1/4)) := by
  norm_num [old,new,min_def]

theorem cumulative : (1:ℝ)-4 < 0 ∧ 0 < (1:ℝ)-4+4 := by norm_num

end Barrier

end KneserPoulsenHigherLiftSystems
