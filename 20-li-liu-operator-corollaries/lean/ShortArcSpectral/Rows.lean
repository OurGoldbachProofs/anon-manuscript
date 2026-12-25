module
public import Atoms
@[expose] public section
namespace ShortArcSpectral

/-- k times the loss e is accounted for before varying the Schur threshold. -/
theorem optimal_row (k e p d : ℝ) :
    (k-1)*e-p/2 ≤ max ((2*k-1)*e-d) (d-p-e) ∧
    max ((2*k-1)*e-(k*e+p/2)) (k*e+p/2-p-e) = (k-1)*e-p/2 := by
  constructor
  · linarith [le_max_left ((2*k-1)*e-d) (d-p-e), le_max_right ((2*k-1)*e-d) (d-p-e)]
  · apply le_antisymm
    · apply max_le <;> linarith
    · exact le_max_of_le_left (by linarith)

theorem optimal_grid (k e c : ℝ) :
    (4*k*e-3*e-1)/3 ≤ max (2*c-1-e) ((2*k-1)*e-c) ∧
    2*((1+2*k*e)/3)-1-e = (2*k-1)*e-(1+2*k*e)/3 := by
  constructor
  · linarith [le_max_left (2*c-1-e) ((2*k-1)*e-c),
      le_max_right (2*c-1-e) ((2*k-1)*e-c)]
  · ring

/-- Simultaneous cutoff for low height, rational envelopes, flat boxes,
the diagonal, and the two non-diagonal row costs. -/
theorem energy_rows {l b p k a e g : ℝ} (hk : 1 ≤ k)
    (he : e ≤ g) (ha : 2*k*g ≤ a-b) (hl : 2*k*g ≤ l)
    (hb : 1/3 ≤ b) (hu : l ≤ 1/3) (hp : l ≤ p) (hq : p ≤ b) :
    (2*k-1)*e-1/3 ≤ -g ∧ (2*k-1)*e-a ≤ -g ∧
    (2*k-1)*e+1-2*b-a ≤ -g ∧ (2*k-1)*e+p-a ≤ -g ∧
    max ((2*k-1)*e-(k*e+p/2)) (k*e+p/2-p-e) ≤ -g := by
  have hm := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 2*k-1)
  have hn := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ k-1)
  rw [(optimal_row k e p 0).2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem transfer_error {m g : ℝ} (h : 2*g ≤ m-1/3) :
    1+m/2 ≤ 7/6+m/2 ∧ 7/6+m/2 ≤ 1+m-g := by constructor <;> linarith

noncomputable def loss (l b a : ℝ) := min (l/2) ((a-b)/2)
theorem square_sum (a l b : ℝ) :
    a-2*loss l b a = max b (a-l) := by
  unfold loss
  rcases le_total (l/2) ((a-b)/2) with h|h
  · rw [min_eq_left h, max_eq_right (by linarith : b ≤ a-l)]; linarith
  · rw [min_eq_right h, max_eq_left (by linarith : a-l ≤ b)]; linarith

/-- The two alternatives for a single spectral layer.
ρ is the exponent of the reciprocal of its mass. -/
theorem layer_barrier {a b p k e ρ : ℝ}
    (h : a ≤ b+2*k*e+ρ ∨ p ≤ 2*k*e+2*ρ) (hk : 1 ≤ k) (hr : 0 ≤ ρ) :
    a-b ≤ 2*k*(e+ρ) ∨ p ≤ 2*k*(e+ρ) := by
  have hh := mul_le_mul_of_nonneg_right hk hr
  rcases h with h|h
  · left; linarith
  · right; linarith

/-- All degrees k: the two choices for the equal five-atom obstruction.
Here the effective size may equal m, as for an arithmetic progression. -/
theorem five_wall (k : ℝ) (hk : 1 ≤ k) (p : ℝ)
    (hs : p ≤ 1/5 ∨ 2/5 ≤ p) :
    23/40 ≤ p + 2*k*(1/10) ∨ p ≤ 2*k*(1/10) := by
  rcases hs with h|h
  · right; linarith
  · left; linarith

theorem three_wall {p : ℝ} (hp : 1/3 ≤ p) :
    1/3 ≤ p ∧ 1/3 ≤ 1-2*(1/3:ℝ) := by exact ⟨hp, by norm_num⟩

#print axioms optimal_row
#print axioms optimal_grid
#print axioms energy_rows
#print axioms transfer_error
#print axioms square_sum
#print axioms layer_barrier
#print axioms five_wall
#print axioms three_wall
end ShortArcSpectral
