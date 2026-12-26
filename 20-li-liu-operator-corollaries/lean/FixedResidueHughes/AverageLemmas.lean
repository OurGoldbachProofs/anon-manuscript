import FixedResidueHughes.DistributionRanges
import FixedResidueHughes.PairVolumes
import FixedResidueHughes.CubicRange

namespace FixedResidueHughes
open Finset

/-- Support can be enlarged only for the entire nonnegative quantity. -/
theorem dropOuterRestriction {ι κ : Type} (s t : Finset ι) (v : ι → Finset κ)
    (h : s ⊆ t) (a b : ι → κ → ℚ) :
    (∑ i ∈ s, ((∑ j ∈ v i, a i j)^2 + (∑ j ∈ v i, b i j)^2)) ≤
     ∑ i ∈ t, ((∑ j ∈ v i, a i j)^2 + (∑ j ∈ v i, b i j)^2) := by
  apply sum_le_sum_of_subset_of_nonneg h
  exact fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem deletingSummand :
    (1:ℚ)^2 > (1+(-1))^2 := by norm_num

theorem joinedCollision (u v k h j m n L : ℤ) (hk : IsCoprime (u*v) k)
    (hc : h*k*m-j*u*v=L)
    (hz : u*v ∣ n*k*m-L) : u*v ∣ (n-h)*m := by
  apply hk.dvd_of_dvd_mul_left
  obtain ⟨a,ha⟩ := hz
  use a-j
  linear_combination ha-hc

theorem slopeSquareUnit (j k v x y : ℤ) (hx : IsCoprime j x)
    (hy : IsCoprime j y) (he : j ∣ v*x^2-k*y^2) :
    j ∣ v ↔ j ∣ k := by
  constructor
  · intro hd
    apply (show IsCoprime j (y^2) from hy.pow_right).dvd_of_dvd_mul_right
    have := dvd_sub (dvd_mul_of_dvd_left hd (x^2)) he
    simpa using this
  · intro hd
    apply (show IsCoprime j (x^2) from hx.pow_right).dvd_of_dvd_mul_right
    have := dvd_add he (dvd_mul_of_dvd_left hd (y^2))
    simpa using this

theorem displacementResidue {K : Type} [Field K] (a b x y : K)
    (ha : a ≠ 0) : (a*y-b*x)/a=y-b/a*x := by field_simp

theorem secondSlope {K : Type} [Field K] (h u v b d : K)
    (hd : d ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0)
    (hx : (v+h*b)/b = (v+h*(b+d))/(b+d)) (he : b+d ≠ 0)
    (hv : v=u) : False := by
  rw [div_eq_div_iff hb he] at hx
  apply mul_ne_zero (show v ≠ 0 by rw [hv]; exact hu) hd
  linear_combination hx

theorem primitiveKernel {K : Type} [Field K] (a b x y : K)
    (h : a ≠ 0 ∨ b ≠ 0) (hz : a*y-b*x=0) :
    ∃ c : K, x=a*c ∧ y=b*c := by
  rcases h with ha|hb
  · use x/a
    constructor
    · field_simp
    · field_simp
      linear_combination hz
  use y/b
  constructor
  · field_simp
    linear_combination -hz
  field_simp

theorem dualBadCost (s z c G : ℚ) (hs : z+c ≤ s) (hz : 0 ≤ z)
    (hg : G ≤ s) : z+2*c+2*G ≤ 4*s := by linarith

theorem oldDiscardWitness :
    1/5+1/5 < bandLeft ∧ 3/5 > bandRight ∧ 1/5 > lastShort ∧
    (1:ℚ)/5+1/5 > 96/1000 ∧ (1:ℚ)/5+1/5+1/5 > 1/2 := by
  norm_num [bandRight,bandLeft,lastShort]

end FixedResidueHughes
