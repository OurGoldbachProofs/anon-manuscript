import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace KneserPoulsenHigherLiftSystems

/-- Forward difference in the increasing squared-radius coordinate. -/
def step (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + h) - f x

def jet (a b : ℝ) (x : ℝ) : ℝ := a * x ^ b

def DPos (f g : ℝ → ℝ) : Prop := ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x

theorem jet_deriv (a b : ℝ) : DPos (jet a b) (jet (a*b) (b-1)) := by
  intro x hx
  unfold jet
  rw [mul_assoc]
  exact (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul a

theorem DPos.step {f g : ℝ → ℝ} (hf : DPos f g) {h : ℝ} (hh : 0 < h) :
    DPos (step h f) (step h g) := by
  intro x hx
  have h1 := (hf (x+h) (add_pos hx hh)).comp x ((hasDerivAt_id' x).add_const h)
  rw [mul_one] at h1
  exact h1.sub (hf x hx)

theorem step_neg_of_deriv_neg {f g : ℝ → ℝ} (hf : DPos f g)
    (hg : ∀ y, 0 < y → g y < 0) {h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    step h f x < 0 := by
  have hanti : StrictAntiOn f (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun z hz => (hf z hz).continuousAt.continuousWithinAt) (by
        intro z hz
        have hz' : 0 < z := interior_subset hz
        rw [(hf z hz').deriv]
        exact hg z hz')
  exact sub_neg.mpr (hanti hx (add_pos hx hh) (lt_add_of_pos_right x hh))

theorem second_jet (a b : ℝ) : DPos (jet (a*b) (b-1)) (jet (a*b*(b-1)) (b-2)) := by
  convert jet_deriv (a*b) (b-1) using 2
  ring_nf

theorem third_jet (a b : ℝ) :
    DPos (jet (a*b*(b-1)) (b-2)) (jet (a*b*(b-1)*(b-2)) (b-3)) := by
  convert jet_deriv (a*b*(b-1)) (b-2) using 2
  ring_nf

theorem wall_four :
    DPos (jet (1/2) (-1/2)) (jet (-1/4) (-3/2)) := by
  convert second_jet 1 (1/2) using 2 <;> norm_num

theorem wall_five_padded_and_six :
    DPos (jet (3/4) (-1/2)) (jet (-3/8) (-3/2)) := by
  convert third_jet 1 (3/2) using 2 <;> norm_num

theorem negative_second_step {a b h x : ℝ} (hc : a*b*(b-1) < 0)
    (hh : 0 < h) (hx : 0 < x) : step h (step h (jet a b)) x < 0 := by
  apply step_neg_of_deriv_neg ((jet_deriv a b).step hh) _ hh hx
  intro y hy
  exact step_neg_of_deriv_neg (second_jet a b)
    (fun z hz => mul_neg_of_neg_of_pos hc (Real.rpow_pos_of_pos hz _)) hh hy

theorem negative_third_step {a b h x : ℝ} (hc : a*b*(b-1)*(b-2) < 0)
    (hh : 0 < h) (hx : 0 < x) : step h (step h (step h (jet a b))) x < 0 := by
  apply step_neg_of_deriv_neg (((jet_deriv a b).step hh).step hh) _ hh hx
  intro y hy
  apply step_neg_of_deriv_neg ((second_jet a b).step hh) _ hh hy
  intro z hz
  exact step_neg_of_deriv_neg (third_jet a b)
    (fun u hu => mul_neg_of_neg_of_pos hc (Real.rpow_pos_of_pos hu _)) hh hz

theorem four_strict {h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    step h (step h (jet 1 (1/2))) x < 0 :=
  negative_second_step (by norm_num) hh hx

theorem six_strict {h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    step h (step h (step h (jet 1 (3/2)))) x < 0 :=
  negative_third_step (by norm_num) hh hx

end KneserPoulsenHigherLiftSystems
