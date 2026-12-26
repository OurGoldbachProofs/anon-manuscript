module
public import PencilFrame

@[expose] public section
namespace PrimeWindowRefinement

/-- Before any choice of one frequency per spatial cell. -/
theorem paired_density {d e a b s z : ℝ}
    (signal : a+b ≤ e)
    (pairing : z+s ≤ 2*(d+a)+2*b) : z+s ≤ 2*d+2*e := by linarith

theorem interval_multiplicity {D P x q g : ℝ}
    (dist : x ≤ D-P) (height : q ≤ P) (slack : D < g) :
    x+q < g := by linarith

theorem common_factor {a t l k u v : ℤ} (bez : u*k+v*t=1)
    (h : t*l + a*k = 0) : t ∣ a := by
  refine ⟨a*v-u*l, ?_⟩
  calc
    a = a*(u*k+v*t) := by rw [bez,mul_one]
    _ = t*(a*v-u*l)+u*(t*l+a*k) := by ring
    _ = _ := by rw [h, mul_zero, add_zero]

/-- Update at one block. The dispersion of the selected difference is paid
only once, since the density recovered at the same step offsets it. -/
theorem block_update {s h g z j j' μ μ' B : ℝ}
    (hz : 0 ≤ z) (count : j' ≤ j+s-z) (size : g=h-z)
    (gain : μ'=B+g-s) (allowed : h+j+s < μ) :
    B+h-j-2*s ≤ μ'-j' ∧ g+j' < μ := by
  constructor <;> linarith

theorem schedule_step (i B s : ℝ) :
    (i+1)*B-((i+1)*(i+6)/2+i)*s =
      (i*B-(i*(i+5)/2+(i-1))*s)+B-(i+4)*s := by ring

theorem initial_pressure {j s B : ℝ} (pairing : j ≤ 2*s) :
    B-3*s ≤ B-j-s := by linarith

theorem final_pressure {K s z j q : ℝ} (density : j ≤ (K+2)*s-z)
    (err : q ≤ s+z) : j+q ≤ (K+3)*s := by linarith

theorem interval_blocks {D m : ℝ} (hd : 420 < D)
    (lo : 27*D/50 ≤ m) (hi : m ≤ 4*D/5) :
    78 < D-m ∧ 10*(D-m)-504 > m ∧
    D+74 < 2*m ∨ (78 < D-m ∧ 2*(D-m)-48 > m ∧ D+26 < 2*m) := by
  by_cases h : 3*D/5 ≤ m
  · left; refine ⟨?_,?_,?_⟩ <;> linarith
  · right; refine ⟨?_,?_,?_⟩ <;> linarith

theorem envelope_floor (K : ℤ) :
    0 ≤ (K-10)*(K-11) := by
  by_cases h : K ≤ 10
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem block_obstruction (K : ℝ) (gap : 0 ≤ (K-10)*(K-11)) :
    K*84 - 6*(K*(K+5)/2+(K-1)) ≤ 336 := by nlinarith

theorem block_ten (D : ℝ) (hd : 420 < D) :
    336 < 10*(D/5)-504 ∧ 4*D/5 < 10*(D/5)-504 := by constructor <;> linarith

theorem early_branch {D m : ℝ} (hd : 420 < D)
    (lo : 11*D/25 ≤ m) (hi : m ≤ 12*D/25) :
    2*m+12 < D ∧ m > 92 ∧ m+12+92 < D ∧
    D+118 < 3*m ∧ 130 < D-m := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem middle_branch {D m : ℝ} (hd : 420 < D)
    (lo : 12*D/25 ≤ m) (hi : m ≤ 27*D/50) :
    2*(D-m)-48 > m ∧ m > 116 ∧ m+12+116 < D ∧
    D+148 < 3*m ∧ 160 < D-m := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem second_link {r s j h t : ℝ} (rs : s ≤ 2*r-2)
    (common : h+j ≤ 2*s) (reduce : t ≤ j) (hh : 0 ≤ h) :
    r+j ≤ 5*r-4 ∧ r+j+h+t-t ≤ 5*r-4 ∧ t+h ≤ 4*r-4 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem general_scale {e r p : ℝ} (he : e ≤ r) (hp : p ≤ r) (hr : 0 ≤ r) :
    e+4*r ≤ 13*r ∧ p+2*r ≤ 13*r ∧ r+2*(3+3)*r = 13*r := by
  refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms paired_density
#print axioms interval_multiplicity
#print axioms common_factor
#print axioms block_update
#print axioms schedule_step
#print axioms initial_pressure
#print axioms final_pressure
#print axioms interval_blocks
#print axioms envelope_floor
#print axioms block_obstruction
#print axioms block_ten
#print axioms early_branch
#print axioms middle_branch
#print axioms second_link
#print axioms general_scale

end PrimeWindowRefinement
