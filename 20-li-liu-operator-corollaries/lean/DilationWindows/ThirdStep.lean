module
public import LocalGeometry

@[expose] public section
namespace DilationWindows

/-- A simple three-edge path has two labels on the numerator side. -/
theorem triple_congruence {p q r d x y s t i j l : ℤ}
    (one : p*x-s=d*i) (two : q*t-s=d*j) (three : r*t-y=d*l) :
    (p*r)*x-q*y=d*(r*(i-j)+q*l) := by
  calc
    _ = r*((p*x-s)-(q*t-s))+q*(r*t-y) := by ring
    _ = _ := by rw [one,two,three]; ring

theorem product_determinant {P b R d x y D m n i j : ℤ}
    (bez : i*x+j*D=1) (one : P*x-b*y=D*m) (two : R*x-d*y=D*n) :
    D ∣ P*d-R*b := by
  refine ⟨i*(d*m-b*n)+j*(P*d-R*b),?_⟩
  calc
    _ = (i*x+j*D)*(P*d-R*b) := by rw [bez,one_mul]
    _ = i*(d*(P*x-b*y)-b*(R*x-d*y))+j*D*(P*d-R*b) := by ring
    _ = _ := by rw [one,two]; ring

theorem third_bound {I m c a x u r s : ℝ}
    (chosen : 1+x-u+a-s-r ≤ I)
    (labels : m ≤ I-a+s) (grid : c ≤ x+a-2*s)
    (paths : 3*I ≤ 2*m+2*c+max 0 (3*a-r)) :
    s ≤ x-a+u+r-1+max 0 (3*a-r) := by linarith

theorem second_bound {I m c a x u r s : ℝ}
    (chosen : 1+x-u+a-s-r ≤ I) (labels : m ≤ I-a+s)
    (grid : c ≤ x+a-2*s) (pairs : 2*I ≤ c+max I (2*m)) (ha : x < a) :
    s ≤ u+r-1 := by
  rcases le_total I (2*m) with h|h
  · rw [max_eq_right h] at pairs; linarith
  · rw [max_eq_left h] at pairs; linarith

theorem thin {x u r a s : ℝ}
    (hx : x ≤ 1/3+1/100000) (hu : u ≤ 1/100000) (hr : r ≤ 1)
    (la : 1/3-2/100000 ≤ a) (ha : a ≤ x)
    (path : s ≤ x-a+u+r-1+max 0 (3*a-r)) : s ≤ 8/100000 := by
  rcases le_total 0 (3*a-r) with h|h
  · rw [max_eq_right h] at path; linarith
  · rw [max_eq_left h] at path; linarith

theorem critical_slot {g d A L : ℝ}
    (lower : 2/3-1/100000 ≤ g) (a : d ≤ A) (b : A ≤ L)
    (cap : L ≤ 397/1000) (pair : g ≤ d+A) (rest : d+A ≤ 2-2*g) :
    1/3-2/100000 ≤ g-d ∧ 2*(L-d) < g-d ∧
    A-(g-d) ≤ 3/100000 ∧ 17/100 < g-d ∧ A-17/100 < g-d := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem critical_mass {F u g : ℝ} (cap : F ≤ 1/3+1/100000)
    (mass : 3*g ≤ 2) (defg : g=1-F+u) :
    u ≤ 1/100000 ∧ 1/3+u ≤ F := by constructor <;> linarith

theorem threshold {a x r : ℝ}
    (ha : 333/1000 ≤ a) (hx : x ≤ 1/3+1/100000)
    (hr : 1-1/100000 ≤ r) :
    3*(2-a)/4 < (3-x)/2 ∧ 2-r < (3-x)/2 := by
  constructor <;> linarith

theorem few_major {a x u s : ℝ}
    (ha : a ≤ 397/1000) (hx : x ≤ 1/3+1/100000)
    (hu : u ≤ 1/100000) :
    x+a/2+a+((1+x)/2-s) < 1+x-u+a-s := by linarith

set_option maxHeartbeats 1200000 in
theorem margins {a t H z g : ℝ}
    (lower : 333/1000 ≤ a) (upper : a ≤ 397/1000)
    (tl : 27/100 ≤ t) (hg : 6666/10000 ≤ g)
    (env : (H ≤ 5/10000 ∧ z ≤ 13342/10000-t) ∨
           (H ≤ 2*a-6666/10000 ∧ z ≤ 4*a-t+1/10000)) :
    let A := 2-t+a
    let W := A/2
    H+2/10000 < a ∧ z < A-2*a ∧ z < 4*a ∧ z < W+a ∧ z+t < 17/10 ∧
    2*H+2*z-A < g+a ∧ 2*H+z-g < g+a ∧ 2*H < g ∧
    2*H+2*(z-W)/3 < g ∧ 2*H+4*z-2*A-2*a < g := by
  dsimp
  rcases env with ⟨_,_⟩|⟨_,_⟩ <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms triple_congruence
#print axioms product_determinant
#print axioms third_bound
#print axioms second_bound
#print axioms thin
#print axioms critical_slot
#print axioms critical_mass
#print axioms threshold
#print axioms few_major
#print axioms margins

end DilationWindows
