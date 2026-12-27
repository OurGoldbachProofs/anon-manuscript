module
public import BooleanFourierAndSunflowers.CubeInfluence
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}


def bitWeight (b : Bool) (p : ℝ) := if b then p else 1-p

def cubeWeight (x : Point n) (p : ℝ) := ∏ i, bitWeight (x i) p

def probAvg (f : Signal n) (p : ℝ) := ∑ x, f x * cubeWeight x p

def event (f : Point n → Bool) : Signal n := fun x => if f x then 1 else 0

def pivotal (f : Point n → Bool) (i : Fin n) : Signal n :=
  fun x => if f x = f (flip i x) then 0 else 1

def probInf (f : Point n → Bool) (i : Fin n) (p : ℝ) := probAvg (pivotal f i) p

theorem probAvg_one (n : ℕ) (p : ℝ) : probAvg (fun _ : Point n => 1) p = 1 := by
  simp only [probAvg,cubeWeight,one_mul]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bitWeight b p)]
  simp [bitWeight]

theorem probAvg_half (f : Signal n) : probAvg f (1/2) = avg f := by
  have he (b : Bool) : bitWeight b (1/2) = 1/(2:ℝ) := by cases b <;> norm_num [bitWeight]
  simp only [probAvg,cubeWeight,he,prod_const,card_fin,← sum_mul,avg,div_pow,one_pow]
  ring

theorem probInf_half (f : Point n → Bool) (i : Fin n) :
    probInf f i (1/2) = inf (fun x => sign (f x)) i := by
  rw [probInf, probAvg_half]
  apply avg_congr
  intro x
  cases hx : f x <;> cases hy : f (flip i x) <;> norm_num [pivotal,sign,diff,hx,hy]

/-- Contribution obtained by differentiating just the i-th coordinate of a product. -/
def coordinateTerm (f : Signal n) (i : Fin n) (p : ℝ) (x : Point n) :=
  f x * ((∏ j ∈ univ.erase i, bitWeight (x j) p) * (if x i then 1 else -1))

theorem probAvg_derivative (f : Signal n) (p : ℝ) :
    HasDerivAt (probAvg f) (∑ i, ∑ x, coordinateTerm f i p x) p := by
  rw [sum_comm]
  apply HasDerivAt.fun_sum (A := fun x q => f x * cubeWeight x q)
  intro x _
  have hb (i : Fin n) : HasDerivAt (bitWeight (x i)) (if x i then 1 else -1) p := by
    cases x i
    · exact (hasDerivAt_id' p).const_sub 1
    · exact hasDerivAt_id' p
  have hp := HasDerivAt.fun_finsetProd (u := univ) (f := fun i => bitWeight (x i))
    (f' := fun i => if x i then 1 else -1) (fun i _ => hb i)
  simpa only [cubeWeight, coordinateTerm,smul_eq_mul,mul_sum] using hp.const_mul (f x)

theorem prob_paired {f : Point n → Bool} (hf : Monotone f)
    (i : Fin n) (p : ℝ) (x : Point n) :
    coordinateTerm (event f) i p x + coordinateTerm (event f) i p (flip i x) =
      pivotal f i x * cubeWeight x p + pivotal f i (flip i x) * cubeWeight (flip i x) p := by
  have he : (∏ j ∈ univ.erase i, bitWeight (flip i x j) p) =
      ∏ j ∈ univ.erase i, bitWeight (x j) p := by
    apply prod_congr rfl
    intro j hj
    simp [flip, (mem_erase.mp hj).1]
  have h0 (h : x i = false) : f x ≤ f (flip i x) := by
    apply hf
    intro j
    by_cases hj : j = i
    · subst j; rw [h]; exact Bool.false_le _
    · simp [flip,hj]
  have h1 (h : x i = true) : f (flip i x) ≤ f x := by
    apply hf
    intro j
    by_cases hj : j = i
    · subst j; rw [h]; exact Bool.le_true _
    · simp [flip,hj]
  unfold coordinateTerm event pivotal cubeWeight
  rw [← mul_prod_erase univ (fun j => bitWeight (x j) p) (mem_univ i),
    ← mul_prod_erase univ (fun j => bitWeight (flip i x j) p) (mem_univ i), he, flip_flip,
    show flip i x i = !x i by simp [flip]]
  have hne : ¬ true ≤ false := by decide
  cases hx : x i <;> cases ha : f x <;> cases hb : f (flip i x) <;>
    simp [hx,ha,hb,bitWeight,hne] at h0 h1 ⊢ <;> ring

theorem coordinate_probability {f : Point n → Bool} (hf : Monotone f) (i : Fin n) (p : ℝ) :
    ∑ x, coordinateTerm (event f) i p x = probInf f i p := by
  let e : Point n ≃ Point n := ⟨flip i,flip i,flip_flip i,flip_flip i⟩
  have hs := sum_congr (s₁ := univ) rfl (fun x _ => prob_paired hf i p x)
  rw [sum_add_distrib,sum_add_distrib,show (∑ x, coordinateTerm (event f) i p (flip i x)) =
      ∑ x, coordinateTerm (event f) i p x from e.sum_comp _,
    show (∑ x, pivotal f i (flip i x) * cubeWeight (flip i x) p) =
      ∑ x, pivotal f i x * cubeWeight x p from e.sum_comp (fun x => pivotal f i x * cubeWeight x p)]
    at hs
  unfold probInf probAvg
  linarith only [hs]

/-- Product differentiation gives Russo–Margulis even at the endpoints and
as a polynomial identity outside the interval of probabilities. -/
theorem russo_margulis {f : Point n → Bool} (hf : Monotone f) (p : ℝ) :
    HasDerivAt (probAvg (event f)) (∑ i, probInf f i p) p := by
  simp_rw [← coordinate_probability hf]
  exact probAvg_derivative _ _

theorem russo_uniform {f : Point n → Bool} (hf : Monotone f) :
    deriv (probAvg (event f)) (1/2) = total (fun x => sign (f x)) := by
  rw [(russo_margulis hf _).deriv]
  exact sum_congr rfl fun i _ => probInf_half f i

end BooleanFourierAndSunflowers.Cube
