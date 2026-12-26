import FixedResidueHughes.DualCongruences

namespace FixedResidueHughes

/-- With two nonzero increments the four square roots at a parallelogram
cannot sum to zero, even if the two middle arguments coincide. -/
theorem oddParallelogram {K : Type} [Field K] (h₂ : (2:K) ≠ 0)
    (a b c d : K) (h : a^2+d^2=b^2+c^2) (e : a+b+c+d=0)
    (u : a^2 ≠ b^2) (v : a^2 ≠ c^2) : False := by
  have hd : d=-(a+b+c) := by linear_combination e
  rw [hd] at h
  have hz : (a+b)*(a+c)=0 := by
    apply (mul_eq_zero.mp (show 2*((a+b)*(a+c))=0 by linear_combination h)).resolve_left h₂
  rcases mul_eq_zero.mp hz with i|i
  · apply u
    linear_combination (a-b)*i
  · apply v
    linear_combination (a-c)*i

theorem criticalCoordinates {K : Type} [Field K] (t V U b : K)
    (ht : t ≠ 0) (hv : V ≠ 0) (h : t*V = -b) :
    t^2=b^2/V^2 ∧ U/t*b= -U*V := by
  have hb : b = -t*V := by linear_combination h
  rw [hb]
  constructor <;> field_simp

theorem liftedDerivative {K : Type} [Field K] (t z a b : K)
    (ht : t ≠ 0) (hz : z ≠ 0) :
    (a*z^2+t^2*b)/(t*z) = a*(z/t)+b*(t/z) := by
  field_simp

theorem poleNonzero {K : Type} [Field K] (a b c u v : K)
    (h : a+b+c=0) (ha : a^2=u) (hb : b^2=v) (hc : c^2=u+v)
    (hu : u ≠ 0) (hv : v ≠ 0) (h₂ : (2:K) ≠ 0) : False := by
  have hz : 2*a*b=0 := by linear_combination (a+b-c)*h-ha-hb+hc
  have he : a ≠ 0 := by
    intro hr
    exact hu (by rw [← ha,hr]; ring)
  have hf : b ≠ 0 := by
    intro hr
    exact hv (by rw [← hb,hr]; ring)
  exact mul_ne_zero (mul_ne_zero h₂ he) hf hz

theorem squareBranchTranslate {K : Type} [Field K] (x y a b : K)
    (h : x*y^2=a) (h' : (x+b)*y^2=a) (hb : b ≠ 0) (ha : a ≠ 0) : False := by
  have hz : b*y^2=0 := by linear_combination h'-h
  rw [(mul_eq_zero.mp hz).resolve_left hb,mul_zero] at h
  exact ha h.symm

theorem missingDivisorCost (d z C T D n a : ℚ)
    (hz : z ≤ d) (ha : a ≤ C-T-(n-1)*D) :
    (n-1)*(D-T)+z-d ≤ C-n*T-a := by linarith

end FixedResidueHughes
