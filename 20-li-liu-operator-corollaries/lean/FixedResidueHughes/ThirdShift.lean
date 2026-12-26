import FixedResidueHughes.SquareAveraging
import FixedResidueHughes.HarmanRanges
import FixedResidueHughes.DualLattice
import FixedResidueHughes.SignedDispersion

namespace FixedResidueHughes

open Finset

theorem cornerDifference {ι : Type} [DecidableEq ι] (S U : Finset ι) (x : ι → ℤ)
    (hu : U ⊆ S) :
    (∑ i ∈ U, x i) ≤ ∑ i ∈ S, max (x i) 0 := by
  apply le_trans (sum_le_sum (s := U) (f := x)
    (g := fun i => max (x i) 0) (fun _ _ => le_max_left _ _))
  exact sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => le_max_right _ _)

/-- A signed sum of small nonzero representatives has a unique maximizing
choice. Positivity of the lost weight detects two different choices. -/
theorem distinctExtreme {ι : Type} [DecidableEq ι] (S U : Finset ι) (x : ι → ℤ)
    (hu : U ⊆ S) (hx : ∀ i ∈ S, x i ≠ 0)
    (h : (∑ i ∈ U, x i) = ∑ i ∈ S, max (x i) 0) :
    U = S.filter (fun i => 0 < x i) := by
  have he : (∑ i ∈ U, x i) = ∑ i ∈ S, if i ∈ U then x i else 0 :=
    by
      rw [← sum_filter]
      exact sum_congr (by ext i; rw [mem_filter]; exact ⟨fun hh => ⟨hu hh,hh⟩,And.right⟩)
        (fun _ _ => rfl)
  have hm : ∀ i ∈ S, (if i ∈ U then x i else 0) ≤ max (x i) 0 := by
    intro i _
    split <;> simp
  have hk := (sum_eq_sum_iff_of_le hm).mp (he.symm.trans h)
  ext i
  rw [mem_filter]
  by_cases hi : i ∈ S
  · have h₁ := hk i hi
    have h₂ := hx i hi
    by_cases hu' : i ∈ U <;> simp [hi,hu'] at h₁ ⊢ <;> omega
  · exact iff_of_false (fun h' => hi (hu h')) (fun h' => hi h'.1)

theorem smallMultiple (p x y : ℤ) (h : |x-y| < p)
    (hd : p ∣ x-y) : x=y := by
  by_contra h'
  apply not_le.mpr h
  apply Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h'))
  rcases le_total 0 (x-y) with he|he
  · rwa [abs_of_nonneg he]
  · rwa [abs_of_nonpos he,dvd_neg]

theorem thirdBudget (r a b c g h : ℚ)
    (hr : 3784/100000 ≤ r) (hr' : r ≤ 37841/1000000)
    (ha : 1025/10000 ≤ a) (ha' : a ≤ 10251/100000)
    (hb : 916/10000 ≤ b) (hb' : b ≤ 9161/100000)
    (hc : 698/10000 ≤ c) (hc' : c ≤ 6981/100000)
    (hg : 0 ≤ g) (hh : 0 ≤ h) :
    let δ := (189:ℚ)/10000
    let η := (1892:ℚ)/100000
    let d := 1/2+δ-2*r
    let T := 2*r+δ+η
    let s := (545:ℚ)/100000
    let t := s-g-h
    let U := T-2*g
    let V := T-2*h
    let C := d-a-b-c
    1/54 < δ ∧ δ < η ∧ δ+η < r ∧ 4*r+δ-η < d/2 ∧ 4*(r+δ)-d/2 < s ∧
    2*t < U-a ∧ 4*t < V-b ∧ 8*t < U-c ∧ 8*t < C/2 ∧
    8*t+max 0 (C-U)+max 0 (C-V) < C ∧ C-T < 4*r := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try linarith
  rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  linarith

theorem thirdLimit (δ η r s : ℚ) (h : δ ≤ η) (hr : η+δ < r)
    (hs : 5*r+7*δ/2-1/4 < s) (hc : 1/2+δ-2*r+22*s < 5*(2*r+δ+η)) :
    δ < 1/50 := by linarith

theorem fourShiftObstruction (δ r s : ℚ) (hd : 1/80 ≤ δ)
    (hr : 3*δ < 2*r) (hs : 8*(r+δ)-(1/2+δ-2*r)/2 < s) :
    2*r+δ < 16*s := by linarith

theorem phasePeriod {K : Type} [Field K] (x a b : K) (hx : x ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (x*a*b)⁻¹ * a = (x*b)⁻¹ := by field_simp

end FixedResidueHughes
