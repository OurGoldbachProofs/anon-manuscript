module
public import DualRowWalk

@[expose] public section
namespace SharedPrimeEstimates

/-- Reuse the degree pair before the second application of Cauchy. -/
theorem image_budget {n u E e p l xi v L a b G N I M H V : ℝ}
    (ncap : G+N ≤ n-u+E+2*a)
    (inc : n-u+E+2*a+b-2*v+l ≤ G+I)
    (imgs : G+M ≤ n+u-2*v-e+2*a-p-xi+L)
    (loss : H=2*u+2*v-E-e-p-2*l-xi+L)
    (cost : V=N+b-I) (hl : 0 ≤ l) :
    V ≤ 2*v ∧ M-N+2*V ≤ H := by constructor <;> linarith

theorem next_zero {N Z H A b : ℝ}
    (ncap : N+H ≤ Z-H) (room : Z-H+2*b < A) :
    N+H+2*b < A := by linarith

theorem next_path {N Z H v V E p xi d z : ℝ}
    (ncap : N+2*H ≤ Z) (vcap : V ≤ 2*v)
    (he : 0 ≤ E) (hp : 0 ≤ p) (hx : 0 ≤ xi)
    (deg : d=2*H+2*V-2*E-3*p-xi)
    (paths : z ≤ N-H+E+2*p+xi+2*d) :
    d ≤ 2*H+4*v ∧ z ≤ Z+H+8*v := by constructor <;> linarith

theorem first_envelope {u v e r s E p l x n h : ℝ}
    (nv : n ≤ h-2*u) (vr : v ≤ r) (vs : v-e ≤ s)
    (he : 0 ≤ E) (hl : 0 ≤ l) (hx : 0 ≤ x) :
    n-u+E+2*p+x+2*(2*u+2*v-E-e-p-2*l-x) ≤ h-3*u+2*(2*u+r+s) := by
  linarith

theorem small_slot_budget {u v e M H : ℝ}
    (bound : v ≤ e+M-u) (price : H ≤ 2*u+2*v-2*e) :
    H ≤ 2*M := by linarith

theorem old_contact (d : ℝ) :
    2*(2/3-d)-3*(71/160)-45*d = 1/480-47*d := by ring

theorem old_ceiling {d : ℝ} (zeroCost : 0 ≤ 2*(2/3-d)-3*(71/160)-45*d) :
    d ≤ 1/22560 := by linarith

/-- The five equal primes remain a constraint for the refined test. -/
theorem five_equal (d t : ℝ) :
    let Y := 2-t
    let H := 2/15+4*d
    let Z := 8/5-t
    let v := 3*d
    2*(2/5)-(2*H+4*v)-2*(Z+H+8*v)+(Y+4/5) = t-2/15-76*d := by
  dsimp
  ring

theorem joint_ceiling {t d : ℝ}
    (balanced : t ≤ 2/9-d/3) (rot : 0 ≤ t-2/15-76*d) :
    d ≤ 4/3435 := by linarith

#print axioms image_budget
#print axioms next_zero
#print axioms next_path
#print axioms first_envelope
#print axioms small_slot_budget
#print axioms old_contact
#print axioms old_ceiling
#print axioms five_equal
#print axioms joint_ceiling

end SharedPrimeEstimates
