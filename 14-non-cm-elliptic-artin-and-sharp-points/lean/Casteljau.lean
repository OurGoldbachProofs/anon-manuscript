import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Casteljau
open Finset
noncomputable section

def step (x : ℝ) (f : ℕ → ℝ) (i : ℕ) := (1-x)*f i + x*f (i+1)

def tri (x : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0,f => f
  | n+1,f => tri x n (step x f)

theorem commute (x y : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    tri x n (step y f) = step y (tri x n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h : step x (step y f) = step y (step x f) := by
      funext i
      simp only [step]
      ring
    rw [tri, h, ih, tri]

def controls (a b : ℝ) (n : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  tri a (n-j) (tri b j f) 0

theorem restrict_step (a b x : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) :
    step x (controls a b (n+1) f) i =
      controls a b n (step ((1-x)*a + x*b) f) i := by
  rw [step]
  unfold controls
  rw [show n+1-i=n-i+1 by omega, show n+1-(i+1)=n-i by omega]
  simp only [tri, commute]
  simp only [step]
  ring

theorem agree (n : ℕ) (x : ℝ) (f g : ℕ → ℝ) (h : ∀ i ≤ n, f i = g i) :
    tri x n f 0 = tri x n g 0 := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    apply ih
    intro i hi
    simp only [step, h i (by omega), h (i+1) (by omega)]

theorem subdivision (a b x : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    tri x n (controls a b n f) 0 = tri ((1-x)*a+x*b) n f 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [tri, agree n x _ _ (restrict_step a b x n f), ih, tri]

theorem positive (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (f : ℕ → ℝ) (h : ∀ i ≤ n, 0 < f i) : 0 < tri x n f 0 := by
  induction n generalizing f with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    apply ih
    intro i hi
    have r := h i (by omega)
    have s := h (i+1) (by omega)
    unfold step
    rcases hx.eq_or_lt with h0 | h0
    · simpa [← h0]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) r.le) (mul_pos h0 s)

inductive Tree (n : ℕ) : (ℕ → ℝ) → Prop
  | leaf {f} (h : ∀ i ≤ n, 0 < f i) : Tree n f
  | fork {f} (s : ℝ) (l : 0 < s) (r : s < 1)
      (L : Tree n (controls 0 s n f)) (R : Tree n (controls s 1 n f)) : Tree n f

theorem tree_pos {n : ℕ} {f : ℕ → ℝ} (t : Tree n f) (x : ℝ)
    (hx : 0 ≤ x) (hu : x ≤ 1) : 0 < tri x n f 0 := by
  induction t generalizing x with
  | leaf h => exact positive n x hx hu _ h
  | @fork f s l r _ _ hl hr =>
    rcases le_total x s with h | h
    · have e := hl (x/s) (by positivity) ((div_le_one l).mpr h)
      rw [subdivision, mul_zero, zero_add, div_mul_cancel₀ _ l.ne'] at e
      exact e
    · have hr' := sub_pos.mpr r
      have e := hr ((x-s)/(1-s)) (div_nonneg (sub_nonneg.mpr h) hr'.le)
        ((div_le_one hr').mpr (by linarith))
      have he : (1-(x-s)/(1-s))*s+(x-s)/(1-s)*1=x := by field_simp; ring
      rw [subdivision, he] at e
      exact e

def horner (x : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0,f => f 0
  | n+1,f => horner x n (fun i => f i + x*f (i+1))

theorem scaled (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    horner x n (fun i => c*f i) = c*(1+x)^n*tri (x/(1+x)) n f 0 := by
  induction n generalizing f c with
  | zero => simp [horner,tri]
  | succ n ih =>
    have eq : (fun i => c*f i + x*(c*f (i+1))) =
        (fun i => c*(1+x)*step (x/(1+x)) f i) := by
      funext i
      dsimp [step]
      field_simp
      ring
    rw [horner, eq, ih, tri, pow_succ]
    ring

theorem expansion (x : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    horner x n f = ∑ i ∈ range (n+1), (n.choose i : ℝ)*f i*x^i := by
  induction n generalizing f with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, ih]
    have eq (i : ℕ) : (n.choose i : ℝ)*(f i+x*f (i+1))*x^i =
        n.choose i*f i*x^i + n.choose i*f (i+1)*x^(i+1) := by ring
    simp_rw [eq]
    rw [sum_add_distrib, sum_range_succ' (fun i => ((n+1).choose i : ℝ)*f i*x^i) (n+1)]
    have zero : (n.choose (n+1) : ℝ)*f (n+1)*x^(n+1) = 0 := by simp
    have first : ∑ i ∈ range (n+1), (n.choose i : ℝ)*f i*x^i =
        ∑ i ∈ range (n+1), (n.choose (i+1) : ℝ)*f (i+1)*x^(i+1) + f 0 := by
      have h := sum_range_succ' (fun i => (n.choose i : ℝ)*f i*x^i) (n+1)
      rw [sum_range_succ (n := n+1), zero] at h
      simpa using h
    rw [first]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
      Nat.cast_one, one_mul, pow_zero, mul_one]
    ring

theorem compact {n : ℕ} (f : ℕ → ℝ) (t : Tree n f) (x : ℝ) (hx : 0 ≤ x) :
    0 < ∑ i ∈ range (n+1), (n.choose i : ℝ)*f i*x^i := by
  have h := scaled x hx n f 1
  simp only [one_mul] at h
  rw [← expansion, h]
  exact mul_pos (by positivity) (tree_pos t _ (by positivity)
    ((div_le_one (by positivity : 0 < 1+x)).mpr (by linarith)))

end
end Casteljau

#print axioms Casteljau.commute
#print axioms Casteljau.restrict_step
#print axioms Casteljau.agree
#print axioms Casteljau.subdivision
#print axioms Casteljau.positive
#print axioms Casteljau.tree_pos
#print axioms Casteljau.scaled
#print axioms Casteljau.expansion
#print axioms Casteljau.compact
