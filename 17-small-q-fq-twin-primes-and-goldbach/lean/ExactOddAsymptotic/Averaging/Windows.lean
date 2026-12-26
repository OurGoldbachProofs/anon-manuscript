import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Averaging.Windows

def survives (n u v : Int) : Prop :=
  0 < n ∧ 3*u ≥ n ∧ u ≤ v ∧ v ≤ 4*u-n ∧ 2*u+5*v ≤ 3*n ∧
    47*v-25*u ≥ 11*n ∧ (14*u+8*v ≤ 9*n ∨ u+6*v ≤ 3*n)

theorem slope (n u v : Int) :
    36*(v-u) < 11*(n-u-v) ↔ 47*v-25*u < 11*n := by omega

theorem gain : 3*1842 < 10*(4358-3800) ∧
    36*(4358-3800) < 11*1842 ∧ 4358*5+2*3800 < 3*10000 := by decide

/-- One choice with integer rounding near the new endpoint. -/
theorem lengths (m delta e a l : Int)
    (he : 1 ≤ e) (hlo : 10*delta ≥ 3*m)
    (gap : 11*m-36*delta ≥ 360*e)
    (ha : 4*a ≤ m-4*e) (ha' : m-4*e < 4*(a+1))
    (hl : 18*l ≤ m-54*e) (hl' : m-54*e < 18*(l+1)) :
    m-(e+4*a) ≥ 3*e ∧ a+l-delta ≥ e ∧ delta-5*l ≥ e ∧
    2*a-9*l ≥ 20*e ∧ m-5*l ≥ e ∧ delta+a-5*l ≥ e ∧ 0 < l := by omega

theorem ceiling (m delta a l : Int) (hshift : 4*a < m)
    (hspan : 9*l < 2*a) (hmix : delta < a+l) :
    36*delta < 11*m := by omega

theorem countingBarrier (m delta a l : Int)
    (hshift : 4*a < m) (hsize : 4*l ≤ a) (hmix : delta < a+l) :
    16*delta < 5*m := by omega

theorem coordinates (n u v : Int) (h : survives n u v) :
    163*u ≥ 58*n ∧ 858*u ≤ 335*n ∧ 163*v ≥ 69*n ∧
    11*v ≤ 5*n ∧ 14*u+8*v ≤ 9*n ∧ 2*v < n ∧ u < v := by
  unfold survives at h
  omega

theorem sieveRoom (n u v : Int) (h : survives n u v) :
    v-u < 2*(n-2*v) ∧ n-2*v < u ∧ 4*(n-2*u) < n+u ∧
    47*(n-2*v) ≤ 25*(n-2*u) ∧ n-2*u < v ∧
    188*(n-2*v) > 25*(n-v) ∧ 94*(n-2*v) ≤ 25*(n-v) ∧
    5*u < 2*n ∧ n-v < 4*(n-u-v) ∧ 3*u+4*v < 3*n := by
  unfold survives at h
  omega

/-- The smaller component of a composite mark may be shared. -/
theorem sharePrime (n u v x w : Int) (h : survives n u v)
    (hx : n-2*u ≤ x) (hy : 2*x ≤ n-v) (hw : n-2*v ≤ w) (hw' : 2*w ≤ u) :
    w < x ∧ x < u ∧ x+2*u-w < n := by
  unfold survives at h
  omega

/-- The union of the two selected sets remains a genuine common divisor. -/
theorem shareUnion (n u v x w : Int) (h : survives n u v)
    (hw : 0 ≤ w) (ht : u+w ≤ v)
    (hm : 25*x+50*(u+w) ≥ 25*n)
    (hx : 50*x < 25*(n-2*u)+47*(n-2*v)) :
    47*v-25*(u+w) < 11*n ∨
      (0 < w ∧ w < x ∧ x < u+w ∧ x+2*(u+w)-w < n) := by
  unfold survives at h
  omega

theorem boxesOnly (n u v : Int) (h : survives n u v) (hu : 8*u ≥ 3*n) :
    u+13*v > 6*n ∧ 2*(u+v) ≤ 3*(n-v) := by
  unfold survives at h
  omega

theorem evenLength (rho d r : Int) (hd : 0 < d) (hr : 0 < r)
    (he : r % 2 = 0) (hm : r*d ≤ rho) (hu : rho < 4*d) : r = 2 := by
  by_cases hf : r = 2
  · exact hf
  have h : 4 ≤ r := by omega
  have h' := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ d by omega)
  omega

end ExactOddAsymptotic.Averaging.Windows
