module
public import Rows
public import Schur

@[expose] public section
namespace ShortArcSpectral

/-- The two consecutive interval lengths have exactly the same multiplier
as the overlap of two sliding windows. -/
theorem window_gram {n d : ℕ} {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    (1-r)*max ((n:ℝ)-d) 0+r*max ((n:ℝ)+1-d) 0 = max ((n:ℝ)+r-d) 0 := by
  rcases le_or_gt d n with hd|hd
  · have h : (d:ℝ) ≤ n := by exact_mod_cast hd
    rw [max_eq_left (by linarith : 0 ≤ (n:ℝ)-d),
        max_eq_left (by linarith : 0 ≤ (n:ℝ)+1-d),
        max_eq_left (by linarith : 0 ≤ (n:ℝ)+r-d)]
    ring
  · have h : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
    rw [max_eq_right (by linarith : (n:ℝ)-d ≤ 0),
        max_eq_right (by linarith : (n:ℝ)+1-d ≤ 0),
        max_eq_right (by linarith : (n:ℝ)+r-d ≤ 0)]
    ring

/-- Keep the mass of the positive kernel, including for a one-point window. -/
theorem kernel_mass {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {b h : ℝ}
    (pos : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = h)
    (cap : ∀ i ∈ s, f i ≤ b) : ∑ i ∈ s, w i * f i ≤ h * b := by
  rw [← mass, right_distribute]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (cap i hi) (pos i hi)

/-- Deleting 2J directions still leaves at least half the layer. -/
theorem rank_cut {m D J T S : ℝ} (hm : 0 ≤ m) (hj : 4*J ≤ D) (ht : 0 ≤ T)
    (tail : m*(D-2*J)*T ≤ S) : m*D*T ≤ 2*S := by
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hm) ht]

noncomputable def band (j : ℝ) := max (5/8) (min (2/3) (3/5+j/2))
noncomputable def rowCost (m : ℝ) :=
  min (max (1/3) (m-1/5)) (min (max (2/5) (m-1/4)) (max (1/2) (m-1/3)))

/-- m is the exponent of the number of active targets, d the exponent
of the multiplicity. The unit model error is retained in both budgets. -/
def Layer (β m d : ℝ) : Prop :=
  0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ d ∧
  m+3*d ≤ β + max (1-band d) d ∧
  m+3*d ≤ β + max (rowCost m) d

theorem restricted_layer {β m d l b : ℝ}
    (h : m+3*d ≤ β + max (max b (m-l)) d) :
    m+d ≤ β+b-2*d ∨ 3*d+l ≤ β ∨ m+d ≤ β-d := by
  rcases le_total (max b (m-l)) d with ht|ht
  · rw [max_eq_right ht] at h; right; right; linarith
  rw [max_eq_left ht] at h
  rcases le_total b (m-l) with hh|hh
  · rw [max_eq_right hh] at h; right; left; linarith
  · rw [max_eq_left hh] at h; left; linarith

theorem thin {β m d : ℝ} (h : Layer β m d) (hb : β < 1/5+3*d) :
    m+d ≤ β+1/3 := by
  obtain ⟨_,_,hd,_,hs⟩ := h
  unfold rowCost at hs
  have hh := hs.trans (add_le_add_right
    (max_le_max (min_le_left _ _) le_rfl) β)
  rcases restricted_layer hh with ha|ha|ha <;> linarith

theorem general_bound {β m d : ℝ} (h : Layer β m d) (hb : β ≤ 1) :
    m+d ≤ β+3/8 ∧
    m+d ≤ max β (1+(β-5/8)/3) ∧
    m+d ≤ max β (1+2*(β-3/5)/7) := by
  obtain ⟨_,hm,hd,hs,_⟩ := h
  rcases le_total (1-band d) d with ht|ht
  · rw [max_eq_right ht] at hs
    exact ⟨by linarith,le_max_of_le_left (by linarith),le_max_of_le_left (by linarith)⟩
  rw [max_eq_left ht] at hs
  have h₁ : 5/8 ≤ band d := le_max_left _ _
  have h₂ : 3/5+d/2 ≤ band d ∨ 2/3 ≤ band d := by
    unfold band
    rcases le_total (2/3:ℝ) (3/5+d/2) with ht'|ht'
    · rw [min_eq_left ht']; right; exact le_max_right _ _
    · rw [min_eq_right ht']; left; exact le_max_right _ _
  refine ⟨by linarith,le_max_of_le_right (by linarith),?_⟩
  rcases h₂ with ha|ha
  · exact le_max_of_le_right (by linarith)
  exact le_max_of_le_right (by linarith)

theorem exact_central : Layer 1 1 (4/35) ∧
    ∀ m d : ℝ, Layer 1 m d → m+d ≤ 39/35 := by
  constructor
  · norm_num [Layer, band, rowCost]
  · intro m d h
    have hh := (general_bound h le_rfl).2.2
    norm_num at hh
    exact hh

theorem middle_saturation {β : ℝ} (lo : 1/5 ≤ β) (hi : β ≤ 5/8) :
    Layer β (3/8+β) 0 := by
  refine ⟨by linarith,by linarith, le_rfl, ?_, ?_⟩
  · norm_num [band]
    linarith
  · refine le_trans ?_ (add_le_add_right (le_max_left _ _) β)
    unfold rowCost
    rw [← sub_le_iff_le_add']
    refine le_min (le_max_of_le_right ?_) (le_min (le_max_of_le_left ?_) (le_max_of_le_left ?_)) <;>
      linarith

theorem hereditary_layer {a m d β l b k : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ d)
    (h : k*(3*d-β) ≤ max (-l) (b-a))
    (hb : k*β < l) (hs : k*m ≤ a) :
    k*(m+d-β) ≤ b := by
  have hp := mul_nonneg (show 0 ≤ k by linarith) hd
  rcases le_total (-l) (b-a) with hx|hx
  · rw [max_eq_right hx] at h; linarith
  · rw [max_eq_left hx] at h; linarith

#print axioms window_gram
#print axioms kernel_mass
#print axioms rank_cut
#print axioms restricted_layer
#print axioms thin
#print axioms general_bound
#print axioms exact_central
#print axioms middle_saturation
#print axioms hereditary_layer
end ShortArcSpectral
