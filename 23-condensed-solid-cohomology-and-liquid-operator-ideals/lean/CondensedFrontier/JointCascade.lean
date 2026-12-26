import CondensedFrontier.JointSketch

/-! Each chosen coordinate has one designated descendant per child.
The accumulated loss uses the current one-norm, not the largest coordinate. -/
noncomputable section
namespace CondensedFrontier.Joint
open Finset
variable {I J K B : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]

def spread (a : ℝ) (f : I → J → K) (i : I) : J × K → ℝ :=
  fun u => if u.2 = f i u.1 then a else 0

omit [Fintype I] in
lemma track (a : ℝ) (f : I → J → K) (i : I) (z : J × K → ℝ) :
    spread a f i ⬝ᵥ z = a * ∑ j, z (j, f i j) := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp [spread,ite_mul]

theorem descend {a μ : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ μ)
    (s : Finset B) (f : B → I → J → K) (i : B → I) (v : B → I → ℝ)
    (hd : ∀ b ∈ s, spread a (f b) (i b) ⬝ᵥ spread a (f b) (i b) = 1)
    (ho : ∀ b ∈ s, ∀ l, i b ≠ l →
      |spread a (f b) (i b) ⬝ᵥ spread a (f b) l| ≤ μ) :
    ∑ b ∈ s, |v b (i b)| ≤
      a * ∑ b ∈ s, ∑ j, |encoded (spread a (f b)) (v b) (j, f b (i b) j)| +
      μ * ∑ b ∈ s, ∑ l, |v b l| := by
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  have h := coherence _ (v b) _ hm (hd b hb) (ho b hb)
  rw [track,abs_mul,abs_of_nonneg ha] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs _ _) ha) _)

def stable (c a u : ℝ) : Prop :=
  0 < u ∧ u ≤ 1/2 ∧ 0 ≤ c ∧ 0 < c-a ∧
  u^2 - (2*c+1)*u + c = 0 ∧ (2*c-u)*(c-a) = a ∧ 1+u ≤ 2*c

lemma endpoint : stable (Real.sqrt 3/2) (1/2) ((Real.sqrt 3-1)/2) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs := Real.sqrt_nonneg 3
  unfold stable
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

lemma endpoint_one : stable 1 ((Real.sqrt 5-1)/2) ((3-Real.sqrt 5)/2) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hs := Real.sqrt_nonneg 5
  unfold stable
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

variable {c a u b r : ℝ}

lemma gap_recurrence (x y l c : ℝ) :
    let t := 2*c*x+(x+y)/2+l
    2*c*t+l = (2*c+1)*(2*c*x+l)-c*(x-y) := by
  dsimp
  ring

lemma first_gap (h : stable c a u) (hr : 0 ≤ r) :
    2*c*((c-a)*b-r) + r - a*b ≤ u*((c-a)*b-r) := by
  obtain ⟨_,_,_,_,_,he,hl⟩ := h
  linarith only [congrArg (· * b) he,mul_le_mul_of_nonneg_right hl hr]

lemma next_gap (h : stable c a u) {x y : ℝ} (hy : y ≤ u*x) :
    (2*c+1)*y-c*x ≤ u*y := by
  obtain ⟨_,hu,hc,_,he,_,_⟩ := h
  have hp : 0 ≤ 2*c+1-u := by linarith
  linarith only [congrArg (· * x) he,mul_le_mul_of_nonneg_left hy hp]

theorem contraction (h : stable c a u) (hr : 0 ≤ r)
    (g : ℕ → ℝ) (hz : g 0 = (c-a)*b-r)
    (hf : g 1 = 2*c*(g 0)+r-a*b)
    (hs : ∀ j, g (j+2) = (2*c+1)*g (j+1) - c*g j) (j : ℕ) :
    g (j+1) ≤ u*g j := by
  induction j with
  | zero => rw [hf,hz]; exact first_gap h hr
  | succ j ih => rw [hs]; exact next_gap h ih

theorem stop_bound (h : stable c a u) (g : ℕ → ℝ)
    (hs : ∀ j, g (j+1) ≤ u*g j) (j : ℕ) (hp : 0 < g j) :
    2^j * g j ≤ g 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu := h.1
    have hl := h.2.1
    have hx : 0 < g j := pos_of_mul_pos_right (hp.trans_le (hs j)) hu.le
    refine le_trans ?_ (ih hx)
    rw [pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [hs j]

end CondensedFrontier.Joint
