import FixedResidueHughes.AverageLemmas

namespace FixedResidueHughes

/-- Two dual points with the same integer lifts differ by a common multiple. -/
theorem fixedLifts (L M R a b u v k : ℤ)
    (h : a*L-u*M=k*R) (h' : b*L-v*M=k*R) :
    M ∣ (a-b)*L := by
  use u-v
  linear_combination h-h'

theorem jointModulus (L M N a b : ℤ)
    (h : M ∣ (a-b)*L) (i : N ∣ (a-b)*L) :
    lcm L (lcm M N) ∣ (a-b)*L :=
  lcm_dvd (dvd_mul_left L _) (lcm_dvd h i)

theorem extraModulus (D L m a b : ℤ) (h : D ∣ a) (i : D ∣ b)
    (c : IsCoprime L D) (d : L ∣ (a-b)*m) :
    L*D ∣ (a-b)*m :=
  c.mul_dvd d (dvd_mul_of_dvd_left (dvd_sub h i) m)

theorem equalRationalPair (L M x y : ℤ) (hc : IsCoprime L M)
    (hs : x*M+y*L=0) (hx : |x| < L) (hy : |y| < M) :
    x=0 ∧ y=0 := by
  constructor
  · apply privateFactor M x y L _ hc hx
    linear_combination hs
  · apply privateFactor L y x M _ hc.symm hy
    linear_combination hs

theorem edgeHeight (D C T g e : ℚ) :
    C-(T-2*g-e)+(D-2*g-e)-C=D-T := by ring

/-- Sum the cost of the short integer lifts and the residual progression. -/
theorem jointCount (n C T D g e z : ℚ) :
    (n-1)*(D-T)+(C-T-(n-1)*D+2*g+e-z)=C-n*T+2*g+e-z := by ring

theorem jointCost (n C T D g e z : ℚ)
    (hg : 0 ≤ g) (he : 0 ≤ e) (h : T+(n-1)*D+z < C) :
    (n-1)*(D-T) + max 0 (C-T-(n-1)*D+2*g+e-z)
      = C-n*T+2*g+e-z := by
  rw [max_eq_right (by linarith : 0 ≤ C-T-(n-1)*D+2*g+e-z)]
  ring

theorem exactBoxFibre (D H g e n : ℚ) :
    n*H-e-(n*D-2*g-e)+n*(D-H) = 2*g := by ring

theorem fourDualCap (δ r s a b : ℚ)
    (hr : 2*δ < r) (he : 9*r+15*δ/2-1/4 < s)
    (ha : a+2*s < 2*(2*r+2*δ)) (hb : b+4*s < 2*(2*r+2*δ))
    (hc : 4*s+(1/2+δ-2*r-a-b)/2 < 4*(2*r+2*δ)) :
    δ < 1/94 := by linarith

theorem diagonalRestriction (d r z t : ℚ) (he : t = 2*r+d)
    (hz : z=9*r+15*d/2-1/4) (hd : 3*d < 2*r)
    (hs : 1/2+d-2*r+14*z < 12*t) :
    d < 1/80 := by linarith

end FixedResidueHughes
