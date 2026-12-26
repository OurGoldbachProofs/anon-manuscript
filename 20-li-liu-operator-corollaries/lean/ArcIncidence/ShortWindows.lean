module
public import DilationCore

@[expose] public section
namespace ArcIncidence

/-- The coefficient of the pole of the principal character cancels on a unit class. -/
theorem localized_residue {q φ : ℝ} (hq : q ≠ 0) (hp : φ ≠ 0) :
    1-(q/φ)*(φ/q)=0 := by
  rw [div_mul_div_comm, mul_comm q φ, div_self (mul_ne_zero hp hq), sub_self]

theorem prefixes {S H X J : ℝ} (bound : S ≤ J*(J*(X*H))) :
    S ≤ J^2*X*H := by linarith

theorem direction_product (d m n h k r : ℤ) :
    d*(m+h*r)*(n-k*r) = d*m*n+d*(h*n-k*m)*r-d*h*k*r^2 ∧
    k*(m+h*r)+h*(n-k*r)=k*m+h*n ∧
    (k*m+h*n)^2-4*h*k*m*n=(h*n-k*m)^2 := by
  refine ⟨?_,?_,?_⟩ <;> ring

theorem difference (A B m t h : ℝ) :
    ((B+h)*A-m*t)-(B*A-m*(t+h))=h*A+m*h := by ring

/-- The cancellation of the common lower frequency in a pair of links. -/
theorem shared_phase (a b x y z j k : ℝ) :
    b*x-a*y-(j-k)=(b*x-z-j)-(a*y-z-k) := by ring

theorem compose_phase (m b q q' f F α j k : ℝ) :
    (m*b)*F-(q'*q)*α-(m*j+q'*k) =
      m*(b*F-q'*f-j)+q'*(m*f-q*α-k) := by ring

theorem length_tests {y d a b : ℝ}
    (lo : 1/3 < y) (price : d=(y-1/3)/4)
    (pos : 0 ≤ a) (flat : y-d ≤ b) :
    0 < d ∧ 2*d < y-d ∧ 1 < 3*(y-d) ∧
    2*d ≤ b-(1-a)/2+(1-y)/4 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem line_lengths {y d a l : ℝ}
    (lo : 1/3 < y) (price : d=(y-1/3)/4)
    (short : a ≤ d) (length : 2*l=y-a-(1-y)/2) :
    5*d/2 ≤ l ∧ 2*l+(1-y)/2=y-a ∧
    (1-a)/2+(1-y)/4+y-1=l ∧ 0 < l := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem short_barrier {y a l : ℝ} (cap : y ≤ 1/3)
    (pos : 0 ≤ a) (length : 2*l=y-a-(1-y)/2) :
    l ≤ 0 ∧ y-1/3 ≤ 0 := by constructor <;> linarith

theorem refinement {s D A μ : ℝ}
    (pos : 0 < s) (scale : 100*s < D) (labels : 100*s < A) (prior : 50*s ≤ μ) :
    20*s < min μ A ∧ 8*s-20*s < 0 ∧ 16*s-20*s < 0 ∧
    26*s-D-min μ A ≤ max (-D/2-μ) (26*s-D-A) := by
  refine ⟨lt_min (by linarith) (by linarith),by linarith,by linarith,?_⟩
  rcases le_total μ A with h|h
  · rw [min_eq_left h]; exact le_max_of_le_left (by linarith)
  · rw [min_eq_right h]; exact le_max_of_le_right le_rfl

theorem iterated_loss {S D A R : ℝ} (s : 0 < S) (d : 100*S < D)
    (a : 100*S < A) (old : R ≤ 0) :
    26*S-D+max R (-A) ≤ max (R-D/2) (26*S-D-A) ∧
    26*S-D+max R (-A) ≤ -D/2 := by
  rcases le_total R (-A) with h|h
  · rw [max_eq_right h]; exact ⟨le_max_of_le_right (by linarith),by linarith⟩
  · rw [max_eq_left h]; exact ⟨le_max_of_le_left (by linarith),by linarith⟩

theorem repeat_bound {y d : ℝ} (lo : 1/3 < y) (price : d=(y-1/3)/4) :
    2*(1-y+d) ≤ 4*y := by linarith

theorem terminal_grid {y R : ℝ} (large : 1-y < R) :
    0 < R+y-1 ∧ R-y-(R+y-1)=1-2*y ∧
    1+R-y-(R+y-1)=2*(1-y) := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem moment_cost {y d k : ℝ} (lo : 1/3 < y) (hi : y ≤ 1/2)
    (price : d=(y-1/3)/4) (loss : k < d/1000) :
    4*d < y ∧ 1-y/2+4*d < 1-k ∧
    2*d+3*y/4 < y-k ∧ d+100*k < 2*d ∧ 3*y-2*k-2*y=y-2*k := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem double_count {Y bad centers err total : ℝ} (h : 0 < Y)
    (lb : Y*bad ≤ total) (ub : total ≤ centers*Y + Y*err) :
    bad ≤ centers + err := by
  apply le_of_mul_le_mul_left _ h
  linarith

#print axioms localized_residue
#print axioms prefixes
#print axioms direction_product
#print axioms difference
#print axioms shared_phase
#print axioms compose_phase
#print axioms length_tests
#print axioms line_lengths
#print axioms short_barrier
#print axioms refinement
#print axioms iterated_loss
#print axioms repeat_bound
#print axioms terminal_grid
#print axioms moment_cost
#print axioms double_count
end ArcIncidence
