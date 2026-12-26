import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
noncomputable section
namespace BernsteinSound
open Finset

def eval (a b : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | n+1, f, i => a*eval a b n f i + b*eval a b n f (i+1)

def chart (a b c d : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  eval a b (n-i) (eval c d i f) 0

theorem interchange (a b c d : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    eval a b n (eval c d 1 f) i = eval c d 1 (eval a b n f) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [eval,ih,ih]
    simp only [eval]
    ring

theorem restricted (a b : ℝ) (n : ℕ) (f g : ℕ → ℝ) (i : ℕ)
    (h : ∀ j ≤ n, f (i+j) = g (i+j)) : eval a b n f i = eval a b n g i := by
  induction n generalizing i with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [eval,eval,ih i (fun j hj => h j (by omega)),ih (i+1)]
    intro j hj
    rw [Nat.add_assoc]
    exact h _ (by omega)

theorem affine (a b c d x y : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) :
    eval x y 1 (chart a b c d (n+1) f) i =
      chart a b c d n (eval (x*a+y*c) (x*b+y*d) 1 f) i := by
  change x * chart a b c d (n+1) f i + y * chart a b c d (n+1) f (i+1) = _
  unfold chart
  rw [Nat.succ_sub hi,Nat.add_sub_add_right]
  have he : eval c d i (eval (x*a+y*c) (x*b+y*d) 1 f) =
      eval (x*a+y*c) (x*b+y*d) 1 (eval c d i f) :=
    funext (interchange c d _ _ i f)
  rw [he,interchange a b,show eval c d (i+1) f =
    eval c d 1 (eval c d i f) by rfl,interchange a b]
  simp only [eval]
  ring

theorem project (a b c d x y : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    eval x y n (chart a b c d n f) 0 =
      eval (x*a+y*c) (x*b+y*d) n f 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change eval x y 1 (eval x y n (chart a b c d (n+1) f)) 0 = _
    rw [← interchange, restricted _ _ _ _
      (chart a b c d n (eval (x*a+y*c) (x*b+y*d) 1 f)) 0,ih,interchange]
    · rfl
    intro i hi
    exact affine _ _ _ _ _ _ _ _ _ (by omega)

theorem monotone (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (f g : ℕ → ℝ) (n i : ℕ)
    (h : ∀ j ≤ n, f (i+j) ≤ g (i+j)) : eval x y n f i ≤ eval x y n g i := by
  induction n generalizing i with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [eval,eval]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _ (fun j hj => h j (by omega))) hx)
      (mul_le_mul_of_nonneg_left (ih _ ?_) hy)
    intro j hj
    rw [Nat.add_assoc]
    exact h _ (by omega)

theorem positive (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (f : ℕ → ℝ) (n i : ℕ)
    (h : ∀ j ≤ n, 0 ≤ f (i+j)) : 0 ≤ eval x y n f i := by
  induction n generalizing i with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [eval]
    refine add_nonneg (mul_nonneg hx (ih _ (fun j hj => h j (by omega))))
      (mul_nonneg hy (ih _ ?_))
    intro j hj
    rw [Nat.add_assoc]
    exact h _ (by omega)

def good (n : ℕ) (f : ℕ → ℝ) := ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ eval x y n f 0

theorem subdivide (n : ℕ) (f : ℕ → ℝ)
    (l : good n (chart 2 0 1 1 n f)) (r : good n (chart 1 1 0 2 n f)) : good n f := by
  intro x y hx hy
  rcases le_total y x with h|h
  · have e := l ((x-y)/2) y (by linarith) hy
    rw [project,show (x-y)/2*2+y*1=x by ring,show (x-y)/2*0+y*1=y by ring] at e
    exact e
  · have e := r x ((y-x)/2) hx (by linarith)
    rw [project,show x*1+(y-x)/2*0=x by ring,show x*1+(y-x)/2*2=y by ring] at e
    exact e

def net (n m : ℕ) (p : ℕ → ℕ → ℝ) (x y : ℝ) :=
  eval (1-x) x n (fun i => eval (1-y) y m (p i) 0) 0

theorem shade (n m : ℕ) (p : ℕ → ℕ → ℝ) (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hp : ∀ i ≤ n, ∀ j ≤ m, 0 ≤ p i j) : 0 ≤ net n m p x y := by
  refine positive _ _ (sub_nonneg.mpr hx.2) hx.1 _ _ _ (fun i hi => ?_)
  refine positive _ _ (sub_nonneg.mpr hy.2) hy.1 _ _ _ (fun j hj => ?_)
  simpa only [zero_add] using hp i hi j hj

theorem inspectNet (n m : ℕ) (p : ℕ → ℕ → ℝ)
    (left : ∀ i ≤ n, good m (chart 2 0 1 1 m (p i)))
    (right : ∀ i ≤ n, good m (chart 1 1 0 2 m (p i)))
    (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ net n m p x y := by
  refine positive _ _ (sub_nonneg.mpr hx.2) hx.1 _ _ _ (fun i hi => ?_)
  rw [zero_add]
  exact subdivide m _ (left i hi) (right i hi) _ _ (sub_nonneg.mpr hy.2) hy.1

theorem tailmap (p : ℕ → ℝ) (n : ℕ) (x : ℝ) (hx : 85 ≤ x)
    (hc : ∀ k ≤ n, 0 ≤ ∑ i ∈ range (n+1),
      if k ≤ i then p i * 85^(i-k) * i.choose k else 0) :
    0 ≤ ∑ i ∈ range (n+1), p i*x^i := by
  have e (i : ℕ) (hi : i ∈ range (n+1)) :
      p i*x^i = ∑ k ∈ range (n+1),
      (if k ≤ i then p i * 85^(i-k) * i.choose k else 0) * (x-85)^k := by
    have h := add_pow (x-85) (85:ℝ) i
    rw [sub_add_cancel] at h
    rw [h,mul_sum]
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro k hk hj
      exact False.elim (hj (mem_range.mpr (by have := mem_range.mp hk; have := mem_range.mp hi; omega)))
    · intro k _ hj
      simp only [ite_eq_right (show ¬k ≤ i from fun h => hj (mem_range.mpr (by omega))),zero_mul]
    · intro k hk _
      rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]
      ring
  rw [sum_congr rfl e,sum_comm]
  refine sum_nonneg fun k hk => ?_
  rw [← sum_mul]
  exact mul_nonneg (hc k (Nat.le_of_lt_succ (mem_range.mp hk))) (pow_nonneg (sub_nonneg.mpr hx) _)

def cap (x y s : ℝ) := (x+s-y)^2/(4*s)
theorem zones (x y m r t : ℝ) (h : |x-y| ≤ m) (hm : m ≤ r) (hr : 0 < r) (ht : r ≤ t) :
    cap x y r ≤ cap x y t := by
  unfold cap
  have ha : (x-y)^2 ≤ r*t := calc
    _ ≤ r^2 := sq_le_sq.mpr (by rw [abs_of_pos hr]; exact h.trans hm)
    _ ≤ _ := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha)]
end BernsteinSound

#print axioms BernsteinSound.interchange
#print axioms BernsteinSound.restricted
#print axioms BernsteinSound.affine
#print axioms BernsteinSound.project
#print axioms BernsteinSound.monotone
#print axioms BernsteinSound.positive
#print axioms BernsteinSound.subdivide
#print axioms BernsteinSound.shade
#print axioms BernsteinSound.inspectNet
#print axioms BernsteinSound.tailmap
#print axioms BernsteinSound.zones
