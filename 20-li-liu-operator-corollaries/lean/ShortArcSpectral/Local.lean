module
public import Arcs

@[expose] public section
namespace ShortArcSpectral

/-- a is the cardinality threshold above the table parameter t. δ is
the saving supplied by the two smooth factors. w is the refined box mesh. -/
theorem choose_scales {a t δ : ℝ} (ha : t < a) (hδ : 0 < δ) :
    ∃ w r : ℝ, 0 < w ∧ 0 < r ∧
      2*r+3*w < δ/2 ∧ t+4*r < a ∧ r+t < a ∧
      (1+t)/2+2*r < (1+a)/2 ∧ 1/8+t/4+2*r < 1/8+a/4-(a-t)/8 := by
  have hm : 0 < min (a-t) δ := lt_min (by linarith) hδ
  have hi := min_le_right (a-t) δ
  have lo := min_le_left (a-t) δ
  refine ⟨min (a-t) δ/100, min (a-t) δ/1000, ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Conditional on the fine decomposition. These are the exponents of
the spectral cutoff, the Type I term and the two Schur row errors. -/
theorem spectral_margin {a t r c : ℝ} (hc : 0 < c)
    (hu : 20*c ≤ r) (ha : t+4*r ≤ a) (hs : r ≤ 1/120) :
    2*((1+t)/2+r)-a+2*c ≤ 1-2*c ∧
    t+r-a+2*c ≤ -2*c ∧ 2*c-r/2 ≤ -2*c ∧
    r/2-1/8 ≤ -2*c ∧ 2*c-1/60 ≤ -2*c := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem clipped_mean {z ν : ℝ} (hz : z ≤ 1/100) (hv : ν ≤ 1/100) :
    1/30+(1-(29/225)/2+ν) < 1-z ∧ 1-29/225 < 1-z := by
  constructor <;> linarith

/-- The centered boxes are taken inside a single common right plateau. -/
theorem plateau {n n₀ x w : ℝ} (lo : 11/10 ≤ n₀) (hi : n₀ ≤ 6/5)
    (hw : w ≤ 1/100) (pw : 0 < w) (hn : |n-n₀| ≤ w/8) (hx : |x-n₀/2| ≤ w/2) :
    501/1000 < x ∧ x < 999/1000 ∧ 501/1000 < n-x ∧ n-x < 999/1000 ∧
    |x-n/2| < w := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hn
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx
  refine ⟨?_,?_,?_,?_,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith

theorem signed_gap {main physical err c : ℝ} (hm : 3*c ≤ main)
    (hp : physical ≤ c) (he : err = physical-main) : err ≤ -2*c := by linarith

theorem windows {γ a δ : ℝ} (ha : a < γ) (hδ : 0 < δ) :
    ∃ z : ℝ, 0 < z ∧ z < δ ∧ a+z < γ ∧ z < 1/100 := by
  have hm := lt_min (lt_min (show 0 < γ-a by linarith) hδ)
    (by norm_num : (0:ℝ) < 1/100)
  let z := min (min (γ-a) δ) (1/100)
  have h₁ : z ≤ γ-a := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : z ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : z ≤ 1/100 := min_le_right _ _
  have hp : 0 < z := hm
  exact ⟨z/2,by linarith,by linarith,by linarith,by linarith⟩

/-- q denotes the number of chosen cells in exponent notation.
The mass cap at every scale follows by summing a uniform term and one cell. -/
theorem sparse_cells {j c q : ℝ} (hc : c = 1-band j) (hq : q = 1-j-c)
    (hu : j ≤ 2/15) :
    2*c ≤ 1-j ∧ 1/6 ≤ 1-j-2*c ∧ 1/3 ≤ q ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → min c (1-s-q) ≤ 1-band s := by
  have h₁ : 5/8 ≤ band j := le_max_left _ _
  have h₂ : 3/5+j/2 ≤ band j :=
    le_max_of_le_right (le_min (by linarith) le_rfl)
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  intro s _ _
  rcases le_total s j with hs|hs
  · apply min_le_of_left_le
    have hh : band s ≤ band j := max_le_max le_rfl (min_le_min le_rfl (by linarith))
    linarith
  apply min_le_of_right_le
  have hh : band s ≤ band j + (s-j) := by
    unfold band
    apply max_le
    · linarith [le_max_left (5/8:ℝ) (min (2/3) (3/5+j/2))]
    apply min_le_of_right_le
    unfold band at h₂
    linarith
  linarith

#print axioms choose_scales
#print axioms spectral_margin
#print axioms clipped_mean
#print axioms plateau
#print axioms signed_gap
#print axioms windows
#print axioms sparse_cells
end ShortArcSpectral
