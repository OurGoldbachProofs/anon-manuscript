import FixedResidueHughes.AverageLemmas

namespace FixedResidueHughes

/-- The exponent from a product of exceptional point conditions is convex in
the logarithm of the divisor, so the two endpoints suffice. -/
theorem pointConditions (C p q z : ℚ) (hc : z ≤ C) (hz : 0 ≤ z)
    (hq : q ≤ p) :
    -C+z/2+max 0 (C-p-z)+max 0 (C-q-z) ≤
      max (-C/2) (max (-q) (C-p-q)) := by
  rcases le_total 0 (C-p-z) with h₁|h₁
  · rw [max_eq_right h₁,max_eq_right (show 0 ≤ C-q-z by linarith)]
    exact le_trans (by linarith : _ ≤ C-p-q) (le_max_of_le_right (le_max_right _ _))
  rw [max_eq_left h₁]
  rcases le_total 0 (C-q-z) with h₂|h₂
  · rw [max_eq_right h₂]
    exact le_trans (by linarith : _ ≤ -q) (le_max_of_le_right (le_max_left _ _))
  rw [max_eq_left h₂]
  exact le_trans (by linarith : _ ≤ -C/2) (le_max_left _ _)

theorem reducedCoordinates (K T p τ : ℚ) (hp : p ≤ max K τ) (ht : 2*T=K+τ) :
    min K τ ≤ 2*T-p := by
  rcases le_total K τ with h|h
  · rw [max_eq_right h] at hp
    rw [min_eq_left h]
    linarith
  rw [max_eq_left h] at hp
  rw [min_eq_right h]
  linarith

theorem exceptionalPlane (C p q z s : ℚ)
    (hc : z ≤ C) (hz : 0 ≤ z) (hq : q ≤ p)
    (hm : s < q) (ht : 2*s < C) (hd : C+s < p+q) :
    -C+z/2+max 0 (C-p-z)+max 0 (C-q-z) < -s := by
  apply lt_of_le_of_lt (pointConditions C p q z hc hz hq)
  simp only [max_lt_iff]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem planeLineDirection {K : Type} [Field K] (x y D : K)
    (hd : D ≠ 0) (h : x ≠ 0 ∨ y ≠ 0) :
    (x ≠ 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y-D*x ≠ 0) ∨ (y ≠ 0 ∧ y-D*x ≠ 0) := by
  by_cases hx : x=0
  · have hy := h.resolve_left (not_not.mpr hx)
    exact Or.inr (Or.inr ⟨hy,by simpa [hx] using hy⟩)
  by_cases hy : y=0
  · exact Or.inr (Or.inl ⟨hx,by simpa [hy] using mul_ne_zero hd hx⟩)
  exact Or.inl ⟨hx,hy⟩

theorem commonTranslate {K : Type} [Field K] (D x y : K)
    (hd : D ≠ 0) (h : (x=0 ∧ y=0) ∨ (x=0 ∧ y-D*x=0) ∨ (y=0 ∧ y-D*x=0)) :
    x=0 ∧ y=0 := by
  rcases h with he|⟨hx,h⟩|⟨hy,h⟩
  · exact he
  · exact ⟨hx,by simpa [hx] using h⟩
  · rw [hy,zero_sub,neg_eq_zero] at h
    exact ⟨(mul_eq_zero.mp h).resolve_left hd,hy⟩

theorem onePlaneProjection (M T s a : ℚ)
    (ha : 2*s < 2*T-2*a) (hc : 2*s+M-a < 2*T) (ht : 4*s < M-a) :
    M+3*s < 3*T ∧ 3*s < T := by constructor <;> linarith

theorem twoPlaneProjection (M T s a b : ℚ)
    (ha : 2*s < 2*T-2*a) (hb : 4*s < 2*T-2*b)
    (hc : 4*s+M-a-b < 2*T) (ht : 8*s < M-a-b) :
    M+7*s < 4*T ∧ 6*s < T := by constructor <;> linarith

end FixedResidueHughes
