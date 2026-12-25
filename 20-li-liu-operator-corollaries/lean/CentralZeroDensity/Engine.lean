module

public import Mathlib

@[expose] public section

namespace CentralZeroDensity

/-- All scales are logarithms to base Q. k is log K, t is log U.
The alternatives are the volume, line and plane estimates respectively. -/
def Collision (u v c p : ℝ) : Prop :=
  let z := 2-c-p
  ∃ k : ℝ, 0 ≤ k ∧ 3-2*v ≤ 2*z+k ∧
    (k ≤ 2*p-z ∨ ∃ t : ℝ,
      ((2*t = 2-z-k) ∨ (t = 1+p-z-k)) ∧
      1+2*v-u + (3-2*v) ≤ 2*z+k + max (2*t) (2*v+t) + (2*v+t))

theorem collision_cases {u v c p : ℝ} (h : Collision u v c p) :
    1+c-2*v ≤ p ∨ (p+c)/2 ≤ u+2*v ∨ p+c-2*v ≤ u+2*v ∨
    1-4*v+2*c ≤ u+2*v ∨ 1-4*v+3*c ≤ u+2*v := by
  unfold Collision at h
  dsimp only at h
  obtain ⟨k,hk,hv,h3|⟨t,ht,hc⟩⟩ := h
  · left; linarith
  rcases ht with h1|h2
  · rcases le_total (2*t) (2*v+t) with h|h
    · rw [max_eq_right h] at hc
      exact Or.inr (Or.inr (Or.inl (by linarith)))
    · rw [max_eq_left h] at hc
      exact Or.inr (Or.inl (by linarith))
  · rcases le_total (2*t) (2*v+t) with h|h
    · rw [max_eq_right h] at hc
      exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · rw [max_eq_left h] at hc
      exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))

theorem two_fifths_rank {u v p : ℝ} (hu : 0 ≤ u) (lo : 2/5 ≤ p) (hi : p ≤ 4/5)
    (h : Collision u v 0 p) : 1/5 ≤ u+2*v := by
  rcases collision_cases h with h1|h1|h1|h1|h1 <;> linarith

theorem forbidden {u v c p : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (bad : u+2*v < 1/4) (lo : 1/2-c ≤ p) (h : Collision u v c p) :
    1+c-2*v ≤ p := by
  rcases collision_cases h with h1|h1|h1|h1|h1 <;> linarith

/-- k is the number of terminal groups. The strict upper bound is
the sum of the single group bounds, the other bound sums all pairs. -/
theorem terminal_five {k : ℕ} (hk : 1 ≤ k) {u v c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (bad : u+2*v < 1/4) (singles : 2-c < (k:ℝ)*(1/2-c))
    (pairs : 2 ≤ k → (k:ℝ)*(1+c-2*v) ≤ 2*(2-c)) :
    k = 5 ∧ 7*c/5 ≤ 2*v-1/5 := by
  have h5 : 5 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at singles <;> linarith
  have hi : k < 6 := by
    by_contra! h6
    have h6' : (6:ℝ) ≤ k := by exact_mod_cast h6
    have hh := mul_le_mul_of_nonneg_right h6' (show 0 ≤ 1+c-2*v by linarith)
    linarith [pairs (by omega)]
  have he : k = 5 := by omega
  subst k
  have hh := pairs (by decide)
  norm_num at hh
  exact ⟨rfl, by linarith⟩

theorem small_atom {v c x h₅ : ℝ} (hv : 2*v < 1/4) (hc : 0 ≤ c)
    (h : 3/8 < h₅) (h' : h₅ ≤ 1/2-c) (hx : x ≤ 1/4)
    (forbid : 1/2-c ≤ x+h₅ → 1+c-2*v ≤ x+h₅) : x < 1/8 := by
  by_contra! hn
  linarith [forbid (by linarith)]

theorem prime_range {v c a : ℝ} (hv : 2*v < 1/4) (hc : 0 ≤ c)
    (s : 4*(1+c-2*v) ≤ 2-c+3*a) (t : 5*a ≤ 2-c) :
    1/3 < a ∧ (5*c-4*(2*v-1/5))/3 ≤ a-2/5 ∧ a-2/5 ≤ -c/5 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Data after the incidence and vertex selections. The prime band
satisfies the four partner inequalities and the smallest group bound. -/
structure Band (u v c r a σ e π₀ ξ : ℝ) : Prop where
  u0 : 0 ≤ u
  c0 : 0 ≤ c
  den : 1-u ≤ r
  denTop : r ≤ 1
  partners : 4*(1+c-2*v) ≤ 2-c+3*a
  smallest : 5*a ≤ 2-c
  level : 0 ≤ σ
  energy : σ ≤ u-1+r
  cell : 0 ≤ e
  sparse : e ≤ u-π₀
  prime : 0 ≤ π₀
  support : π₀ ≤ σ
  heavy : 0 ≤ ξ

noncomputable def loss (v a σ : ℝ) := max 0 (2*(a-2/5)+(2*v-1/5)-2*σ)
noncomputable def height (u v a σ e π₀ ξ : ℝ) :=
  2*(u-e)+2*σ-3*π₀-ξ+loss v a σ
def mass (u v e π₀ ξ : ℝ) := 1+2*v-2*u+e+2*π₀+ξ

theorem graph_bounds {u v c r a σ e π₀ ξ : ℝ} (b : Band u v c r a σ e π₀ ξ)
    (bad : u+2*v < 1/4) :
    let w := 2*v-1/5
    let H := height u v a σ e π₀ ξ
    let z := mass u v e π₀ ξ + 2*H
    let g := 1-2*v
    0 ≤ w ∧ 1/3 < a ∧ 2*a < r ∧ 2*(r-a) < 2-a ∧ 2-a < 2*r ∧
    1/12 < a-2*v-2*u ∧ σ < a-(u-e)+π₀ ∧
    σ < a-2*(u-e)+2*π₀+ξ-loss v a σ ∧ H+σ < a ∧
    H < 1/5-3*w ∧ z < 3/2-3*w ∧ z < 4*a ∧ 4*a ≤ 2-a ∧
    z-r < 11/20 ∧ 2*z-2-a ≤ 3/5 ∧
    2*H+3/5-g-a ≤ -1/5-11*w/3 ∧ 2*H-(a-2/5)-g ≤ -2/5-11*w/3 ∧
    z-6/5-a ≤ -1/30 := by
  obtain ⟨hu,hc,hr,ht,hp,hm,hs,hσ,he,hd,hπ,hπ',hi⟩ := b
  have hw : 0 ≤ 2*v-1/5 := by linarith
  have hl : loss v a σ ≤ 2*v-1/5 := by
    exact max_le hw (by linarith)
  have hZ : mass u v e π₀ ξ + 2*height u v a σ e π₀ ξ < 4*a := by
    unfold mass height loss
    rcases le_total (2*(a-2/5)+(2*v-1/5)-2*σ) 0 with h|h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith
  dsimp only [height,mass] at hZ ⊢
  refine ⟨hw,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Lower and upper exponent budgets for one retained graph and one row scale.
D logs the number of paths per selected ordered pair, W the row weight. -/
structure Paths (u v a σ e π₀ ξ V degree D W : ℝ) : Prop where
  order : V ≤ mass u v e π₀ ξ
  rectangles :
    (1+2*v-2*σ-e)+4*a-4*(u-e)+3*π₀+ξ-loss v a σ ≤
      degree + (1+2*v-2*u+e+2*a)
  popular : 2*degree ≤ D+V
  lower : 6/5 ≤ W
  upper : W ≤ 4*a-D
  rotation : degree ≤ (W-(1-2*v))/2 + (4*a-W) - D/2 + max 0 (2*W-2-2*a)

theorem row_budget {u v c r a σ e π₀ ξ : ℝ} (b : Band u v c r a σ e π₀ ξ) :
    let w := 2*v-1/5
    let H := height u v a σ e π₀ ξ
    let z := mass u v e π₀ ξ + 2*H
    H-(1-2*v)/2+2*z-2-2*a ≤ 16*(u+2*v-1/4)-35*w/6 := by
  obtain ⟨hu,hc,hr,ht,hp,hm,hs,hσ,he,hd,hπ,hπ',hi⟩ := b
  have hw : 0 ≤ 2*v-1/5 := by linarith
  have hl : loss v a σ ≤ 2*v-1/5 := max_le hw (by linarith)
  dsimp only [height,mass]
  linarith

theorem five_group {u v c r a σ e π₀ ξ V degree D W : ℝ}
    (b : Band u v c r a σ e π₀ ξ) (p : Paths u v a σ e π₀ ξ V degree D W) :
    1/4 ≤ u+2*v := by
  by_contra! bad
  obtain ⟨hw,_,_,_,_,_,_,_,_,hH,hz,_⟩ := graph_bounds b bad
  have hrow := row_budget b
  have hdeg : 2*a-height u v a σ e π₀ ξ ≤ degree := by
    unfold height
    linarith only [p.rectangles]
  have hZ : 4*a-D ≤ mass u v e π₀ ξ + 2*height u v a σ e π₀ ξ := by
    linarith only [p.order,p.popular,hdeg]
  have h := p.rotation
  rcases le_total (2*W-2-2*a) 0 with h₁|h₂
  · rw [max_eq_left h₁] at h
    linarith only [h,hdeg,hZ,hH,hz,hw,p.lower]
  · rw [max_eq_right h₂] at h
    linarith only [h,hdeg,hZ,hrow,hw,bad,p.upper]

def Reduction (u v c : ℝ) : Prop :=
  (∃ p, 1/2-c ≤ p ∧ p < 1+c-2*v ∧ Collision u v c p) ∨
  ∃ r a σ e π₀ ξ V degree D W, Band u v c r a σ e π₀ ξ ∧
    Paths u v a σ e π₀ ξ V degree D W

theorem three_eighths_rank {u v c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c)
    (s : Reduction u v c) : 1/4 ≤ u+2*v := by
  by_contra! bad
  rcases s with ⟨p,lo,hi,col⟩|⟨_,_,_,_,_,_,_,_,_,_,b,g⟩
  · exact (not_le.mpr hi) (forbidden hu hc bad lo col)
  · exact (not_le.mpr bad) (five_group b g)

theorem boundary :
    Band (1/20) (1/10) 0 1 (2/5) (1/20) 0 0 0 ∧
    Paths (1/20) (1/10) (2/5) (1/20) 0 0 0 (11/10) (3/5) (1/10) (3/2) := by
  constructor <;> constructor <;> norm_num [height,mass,loss,max_def]

#print axioms collision_cases
#print axioms two_fifths_rank
#print axioms forbidden
#print axioms terminal_five
#print axioms small_atom
#print axioms prime_range
#print axioms graph_bounds
#print axioms row_budget
#print axioms five_group
#print axioms three_eighths_rank
#print axioms boundary

end CentralZeroDensity
