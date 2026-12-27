module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

abbrev Point (n : ℕ) := Fin n → Bool
abbrev Index (n : ℕ) := Finset (Fin n)
abbrev Signal (n : ℕ) := Point n → ℝ

def avg (f : Signal n) : ℝ := (∑ x, f x) / (2:ℝ)^n
def mass (f : Signal n) : ℝ := avg fun x => (f x)^2
def fourth (f : Signal n) : ℝ := avg fun x => (f x)^4
def variance (f : Signal n) := mass f - (avg f)^2

theorem avg_congr {f g : Signal n} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_mono {f g : Signal n} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem avg_nn {f : Signal n} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem mass_nn (f : Signal n) : 0 ≤ mass f := avg_nn fun _ => sq_nonneg _

theorem avg_const (c : ℝ) : avg (fun _ : Point n => c) = c := by
  simp [avg, Point]

theorem avg_add (f g : Signal n) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : Signal n) : avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

theorem avg_scale (c : ℝ) (f : Signal n) : avg (fun x => c * f x) = c * avg f := by
  simp [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum {α : Type} (s : Finset α) (f : α → Signal n) :
    avg (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, avg (f a) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

theorem avg_cs (f g : Signal n) : (avg fun x => f x * g x)^2 ≤ mass f * mass g := by
  unfold mass avg
  rw [div_pow, div_mul_div_comm, sq ((2:ℝ)^n)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

def sign (b : Bool) : ℝ := if b then -1 else 1
def chi (s : Index n) (x : Point n) : ℝ := ∏ i ∈ s, sign (x i)
def coef (f : Signal n) (s : Index n) := avg fun x => f x * chi s x
def synth (a : Index n → ℝ) (x : Point n) := ∑ s, a s * chi s x
def noise (r : ℝ) (f : Signal n) := synth fun s => r^s.card * coef f s

@[simp] theorem sign_sq (b : Bool) : (sign b)^2 = 1 := by cases b <;> norm_num [sign]

@[simp] theorem chi_sq (s : Index n) (x : Point n) : (chi s x)^2 = 1 := by
  simp [chi, ← prod_pow]

@[simp] theorem chi_empty (x : Point n) : chi ∅ x = 1 := by simp [chi]
@[simp] theorem coef_empty (f : Signal n) : coef f ∅ = avg f := by simp [coef]

def flip (i : Fin n) (x : Point n) : Point n := fun j => if j = i then !x j else x j

@[simp] theorem flip_flip (i : Fin n) (x : Point n) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem avg_flip (i : Fin n) (f : Signal n) : avg (fun x => f (flip i x)) = avg f := by
  unfold avg
  exact congrArg (· / (2:ℝ)^n) (Equiv.sum_comp (show Point n ≃ Point n from
    ⟨flip i, flip i, flip_flip i, flip_flip i⟩) f)

theorem chi_flip {i : Fin n} (s : Index n) (x : Point n) :
    chi s (flip i x) = if i ∈ s then -chi s x else chi s x := by
  have fixed (t : Index n) (ht : i ∉ t) : chi t (flip i x) = chi t x := by
    refine prod_congr rfl fun j hj => ?_
    simp [flip, show j ≠ i from fun e => ht (e ▸ hj)]
  split
  next hi =>
    have aux := fixed (s.erase i) (notMem_erase _ _)
    have he : sign (flip i x i) = -sign (x i) := by cases h : x i <;> simp [flip, h, sign]
    unfold chi at *
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase s (fun j => sign (x j)) hi, aux, he, neg_mul]
  next hi => exact fixed s hi


theorem orthogonal (s t : Index n) :
    avg (fun x => chi s x * chi t x) = if s = t then 1 else 0 := by
  split
  next h => subst t; simp only [← sq, chi_sq, avg_const]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! e
      exact h (Finset.ext e)
    have he := avg_flip i (fun x => chi s x * chi t x)
    have e : avg (fun x => chi s (flip i x) * chi t (flip i x)) =
        -1 * avg (fun x => chi s x * chi t x) := by
      rw [← avg_scale]
      apply avg_congr
      intro x
      rw [chi_flip, chi_flip]
      by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [a,b] at hi ⊢
    linarith only [e, he]

theorem kernel (x y : Point n) :
    (∑ s : Index n, chi s x * chi s y) = if x = y then (2:ℝ)^n else 0 := by
  simp only [chi, ← prod_mul_distrib]
  rw [← powerset_univ, ← prod_add_one]
  split
  next h =>
    subst y
    simp [← sq]
    norm_num
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [sign]

theorem expansion (f : Signal n) : synth (coef f) = f := by
  funext y
  unfold synth coef avg
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, kernel]
  simp

theorem planch (f g : Signal n) :
    avg (fun x => f x * g x) = ∑ s, coef f s * coef g s := by
  calc
    _ = avg (fun x => ∑ s, coef f s * (g x * chi s x)) := by
      apply avg_congr
      intro x
      rw [← congrFun (expansion f) x]
      simp only [synth, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [avg_sum]; simp only [avg_scale, coef]

theorem parseval (f : Signal n) : mass f = ∑ s, (coef f s)^2 := by
  simp only [mass, sq, planch]

theorem coef_synth (a : Index n → ℝ) (s : Index n) : coef (synth a) s = a s := by
  simp only [coef, synth, sum_mul, mul_assoc]
  rw [avg_sum]
  simp only [avg_scale, orthogonal]
  simp

theorem mass_synth (a : Index n → ℝ) : mass (synth a) = ∑ s, (a s)^2 := by
  simp only [parseval, coef_synth]

theorem coef_noise (r : ℝ) (f : Signal n) (s : Index n) :
    coef (noise r f) s = r^s.card * coef f s := coef_synth _ _

theorem coef_chi (s t : Index n) : coef (chi s) t = if s = t then 1 else 0 :=
  orthogonal s t

theorem coef_add (f g : Signal n) (s : Index n) :
    coef (fun x => f x + g x) s = coef f s + coef g s := by
  simp only [coef, add_mul, avg_add]

theorem coef_scale (c : ℝ) (f : Signal n) (s : Index n) :
    coef (fun x => c * f x) s = c * coef f s := by
  simp only [coef, mul_assoc, avg_scale]

end BooleanFourierAndSunflowers.Cube
