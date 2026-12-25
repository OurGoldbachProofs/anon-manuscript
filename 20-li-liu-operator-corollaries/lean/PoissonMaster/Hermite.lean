import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The two generating functions obey the same first-order differential equation
with opposite slopes. Differentiating the Gaussian MGF gives the exact moment
recursion. This avoids interchanging an infinite double series and an integral. -/
namespace PoissonMaster
namespace Gaussian
open ProbabilityTheory MeasureTheory Polynomial
noncomputable section
set_option maxHeartbeats 600000

def pol (n : ℕ) : ℝ[X] := (Polynomial.hermite n).map (Int.castRingHom ℝ)

def He (n : ℕ) (x : ℝ) : ℝ := (pol n).eval x

theorem pol_zero : pol 0 = 1 := by simp [pol]

theorem pol_next (n : ℕ) : pol (n+1) = X * pol n - derivative (pol n) := by
  simp only [pol, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
    map_X, derivative_map]

theorem lowering (n : ℕ) : derivative (pol (n+1)) = C ((n:ℝ)+1)*pol n := by
  induction n with
  | zero => simp [pol_next, pol_zero]
  | succ n ih =>
    rw [pol_next (n+1), map_sub, derivative_mul, ih, derivative_C_mul,
      derivative_X, one_mul, Nat.cast_succ]
    rw [pol_next n]
    simp only [map_add, map_one]
    ring

theorem He_zero (x : ℝ) : He 0 x = 1 := by simp [He, pol_zero]

theorem He_one (x : ℝ) : He 1 x = x := by simp [He, pol_next 0, pol_zero]

theorem He_next (n : ℕ) (x : ℝ) :
    He (n+2) x = x * He (n+1) x - (n+1:ℝ) * He n x := by
  unfold He
  rw [pol_next (n+1), lowering]
  simp only [eval_sub, eval_mul, eval_X, eval_C]

theorem affineODE {𝕜 : Type*} [NontriviallyNormedField 𝕜] (f : 𝕜 → 𝕜) (a b : 𝕜)
    (smooth : ∀ m : ℕ, ContDiff 𝕜 m f)
    (ode : ∀ t, HasDerivAt f ((a + b*t)*f t) t) (n : ℕ) (t : 𝕜) :
    iteratedDeriv (n+2) f t = (a + b*t)*iteratedDeriv (n+1) f t +
      b*(n+1:𝕜)*iteratedDeriv n f t := by
  have da (z : 𝕜) : HasDerivAt (fun y => a + b*y) b z := by
    simpa using ((hasDerivAt_id' z).const_mul b).const_add a
  have df (m : ℕ) (z : 𝕜) :
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f z) z := by
    rw [iteratedDeriv_succ]
    exact (ContDiff.differentiable_iteratedDeriv' m (by simpa using smooth (m+1)) z).hasDerivAt
  induction n generalizing t with
  | zero =>
    have one : iteratedDeriv 1 f = fun z => (a+b*z)*f z := by
      funext z
      simpa using (ode z).deriv
    rw [iteratedDeriv_succ,one]
    refine ((da t).mul (ode t)).deriv.trans ?_
    simp only [iteratedDeriv_zero, Nat.cast_zero]
    ring
  | succ n ih =>
    have h := ((da t).mul (df (n+1) t)).add ((df n t).const_mul (b*(n+1:𝕜)))
    conv_lhs => rw [iteratedDeriv_succ, funext ih]
    refine h.deriv.trans ?_
    push_cast
    ring

theorem generating (x : ℝ) (z : ℂ) :
    HasSum (fun n => (He n x : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.exp (z*x - z^2/2)) := by
  let f : ℂ → ℂ := fun t => Complex.exp (t*x - t^2/2)
  have smooth (m : ℕ) : ContDiff ℂ m f := by unfold f; fun_prop
  have ode (t : ℂ) : HasDerivAt f (((x:ℂ) + (-1)*t)*f t) t := by
    have d := (((hasDerivAt_id' t).mul_const (x:ℂ)).sub
      (((hasDerivAt_id' t).pow 2).div_const 2)).cexp
    unfold f
    convert d using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring
  have d (n : ℕ) : iteratedDeriv n f 0 = (He n x : ℂ) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [f, He_zero]
    | one =>
      rw [iteratedDeriv_one, (ode 0).deriv, He_one]
      simp [f]
    | more n h k =>
      rw [affineODE f x (-1) smooth ode n 0, h, k, He_next]
      push_cast
      ring
  have hd : Differentiable ℂ f := fun t => (ode t).differentiableAt
  refine (Complex.hasSum_taylorSeries_of_entire hd 0 z).congr_fun (fun n => ?_)
  rw [d, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

theorem generating_real (x z : ℝ) :
    HasSum (fun n => He n x * z ^ n / (n.factorial : ℝ))
      (Real.exp (z*x - z^2/2)) := by
  rw [← Complex.hasSum_ofReal]
  simpa using generating x z

def standard := gaussianReal 0 1

theorem mgf_standard :
    mgf id standard = fun t => Real.exp (t^2 / 2) := by
  simp [standard,mgf_id_gaussianReal]

theorem joint_mgf (z w : ℝ) :
    (∫ x, Real.exp ((z+w)*x) ∂standard) = Real.exp ((z+w)^2/2) :=
  congrFun mgf_standard (z+w)

theorem raw_recur (n : ℕ) :
    (∫ x, x^(n+2) ∂standard) = (n+1:ℝ) * ∫ x, x^n ∂standard := by
  let f : ℝ → ℝ := fun t => Real.exp (t^2 / 2)
  have h (m : ℕ) : iteratedDeriv m f 0 = ∫ x, x^m ∂standard := by
    rw [show f = mgf id standard from mgf_standard.symm,
      iteratedDeriv_mgf_zero (by simp [standard])]
    rfl
  have ode (t : ℝ) : HasDerivAt f ((0+1*t)*f t) t := by
    unfold f
    convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1
    simp only [Pi.pow_apply]
    ring
  rw [← h, ← h, affineODE f 0 1 (by intro m; unfold f; fun_prop) ode]
  ring

end
end Gaussian
end PoissonMaster
