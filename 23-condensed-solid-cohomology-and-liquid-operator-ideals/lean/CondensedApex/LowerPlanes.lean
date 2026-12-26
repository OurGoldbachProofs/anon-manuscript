import CondensedApex.LowerExpansion

/-! A polyhedral certificate for all independent perturbations of the two weights. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
namespace CondensedApex.Rigidity
open CondensedFrontier.Lower
open CondensedAnalytic.LiquidTheory.Price

def paired (a : ℝ) (u v : Vec) (i : I) :=
  root (high a u * normSq a v) + root (solo u i * normSq a v) +
    root (rest u i * (high a v+solo v i)) + root (rest u i * rest v i)

def pivot (a : ℝ) (u v : Vec) :=
  root (normSq a u * normSq a v) + root (2*solo u 1 * rest v 1) +
    root (2*solo u 2 * rest v 2) + root (2*solo u 3 * rest v 3)

def plane (u v : Vec) (i : I) := -193*u 0 + 424*v 0 + 17*u i - 202*v i

variable {a t : ℝ} {u v : Vec}

lemma scaled_error {x r : ℝ} (hr : |r| ≤ 1/1000) (hx : |x| ≤ t) : r*x ≤ t/1000 := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul hr hx (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma row_plane (ha : window a) (hu : Motion t u) (hv : Motion t v)
    (i : I) (hi : i ≠ 0) :
    paired a u v i ≤ splitCost a + (plane u v i + 5*t)/1000 := by
  have h₁ := expansion_cost hu.pos hu.tiny (high_exp ha hu) (norm_exp ha hv)
  have h₂ := expansion_cost hu.pos hu.tiny (solo_exp hu i) (norm_exp ha hv)
  have h₃ := expansion_cost hu.pos hu.tiny (rest_exp hu i hi) (joined_exp ha hv i)
  have h₄ := expansion_cost hu.pos hu.tiny (rest_exp hu i hi) (rest_exp hv i hi)
  rw [one_mul] at h₂
  rw [show (2:ℝ)*2 = 4 by norm_num] at h₄
  have h : paired a u v i ≤ splitCost a + rowHead a*u 0 + colHead a*v 0 +
      rowTail a*u i+colTail a*v i + 4*t/10000 := by
    unfold paired splitCost rowHead colHead rowTail colTail
    linarith only [h₁,h₂,h₃,h₄]
  have b := errors ha
  unfold plane
  linarith only [h,hu.pos,scaled_error b.row (hu.small 0),
    scaled_error b.col (hv.small 0),scaled_error b.fst (hu.small i),
    scaled_error b.snd (hv.small i)]

lemma pivot_plane (ha : window a) (hu : Motion t u) (hv : Motion t v) :
    pivot a u v ≤ pivotCost a + (-779*(u 0+v 0)+3*t)/1000 := by
  have h₀ := expansion_cost hu.pos hu.tiny (norm_exp ha hu) (norm_exp ha hv)
  have e (i : I) (hi : i ≠ 0) := expansion_cost hu.pos hu.tiny
    (double_exp hu i) (rest_exp hv i hi)
  have h₁ := e 1 (by decide)
  have h₂ := e 2 (by decide)
  have h₃ := e 3 (by decide)
  rw [show (2:ℝ)*2 = 4 by norm_num] at h₁ h₂ h₃
  have h : pivot a u v ≤ pivotCost a + both a*(u 0+v 0)+4*t/10000 := by
    unfold pivot pivotCost both
    linarith only [h₀,h₁,h₂,h₃,congrArg (fun r => r*CondensedFrontier.Lower.slope 4) hu.cent,
      congrArg (fun r => r*CondensedFrontier.Lower.slope 4) hv.cent]
  linarith only [h,hu.pos,scaled_error (errors ha).common (hu.small 0),
    scaled_error (errors ha).common (hv.small 0)]

lemma centering (hu : Motion t u) (hv : Motion t v)
    (h : ∀ i, i ≠ 0 → 0 ≤ plane u v i+5*t) :
    0 ≤ -596*u 0+1474*v 0+15*t := by
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  unfold plane at h₁ h₂ h₃
  linarith only [hu.cent,hv.cent,h₁,h₂,h₃]

lemma collapse (hu : Motion t u) (hv : Motion t v)
    (h : ∀ i, i ≠ 0 → 0 ≤ plane u v i+5*t)
    (k : ∀ i, i ≠ 0 → 0 ≤ plane v u i+5*t)
    (p : 0 ≤ -779*(u 0+v 0)+3*t) (i : I) : |u i| < t := by
  have hx := centering hu hv h
  have hy := centering hv hu k
  have ht := hu.pos
  have box (j : I) (hj : j ≠ 0) : t*(-1/2) ≤ u j := by
    have H (r : I) (hr : r ≠ 0) : u r ≤ t/5 := by
      have h₂ := k r hr
      unfold plane at h₂
      linarith only [h₂,hx,hy,p,ht,(abs_le.mp (hv.small r)).2]
    have b₁ := H 1 (by decide)
    have b₂ := H 2 (by decide)
    have b₃ := H 3 (by decide)
    have hix := (by decide : ∀ l : I, l ≠ 0 → l = 1 ∨ l = 2 ∨ l = 3) j hj
    rcases hix with rfl|rfl|rfl <;> linarith only [b₁,b₂,b₃,hx,hy,p,ht,hu.cent]
  by_cases hi : i = 0
  · subst i
    rw [abs_lt]
    constructor <;> linarith only [hx,hy,p,ht]
  have b := box i hi
  have h₂ := k i hi
  unfold plane at h₂
  rw [abs_lt]
  constructor <;> linarith only [h₂,hx,hy,p,ht,(abs_le.mp (hv.small i)).2,b]

/-- Seven upper prices. For normalized perturbations the center is a strict
local maximum whenever the two central prices meet. -/
theorem strict_drop (ha : window a) (meet : splitCost a = pivotCost a)
    (hu : Motion t u) (hv : Motion t v)
    (hit : ∃ i, t ≤ |u i| ∨ t ≤ |v i|) :
    pivot a u v < splitCost a ∨
    (∃ i, i ≠ 0 ∧ paired a u v i < splitCost a) ∨
    (∃ i, i ≠ 0 ∧ paired a v u i < splitCost a) := by
  by_contra! bad
  have h (i : I) (hi : i ≠ 0) : 0 ≤ plane u v i+5*t := by
    linarith only [bad.2.1 i hi,row_plane ha hu hv i hi]
  have k (i : I) (hi : i ≠ 0) : 0 ≤ plane v u i+5*t := by
    linarith only [bad.2.2 i hi,row_plane ha hv hu i hi]
  have p : 0 ≤ -779*(u 0+v 0)+3*t := by
    linarith only [bad.1,pivot_plane ha hu hv,meet]
  obtain ⟨i,hi|hi⟩ := hit
  · exact (not_lt.mpr hi) (collapse hu hv h k p i)
  · rw [add_comm (u 0)] at p
    exact (not_lt.mpr hi) (collapse hv hu k h p i)

end CondensedApex.Rigidity
