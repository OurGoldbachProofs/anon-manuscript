module
public import PencilFrame

@[expose] public section
namespace PrimeWindowRefinement

/-- The paired transitions keep the order of the positional and spectral
labels opposite. -/
theorem walk_join (a b c d x y z f g h : ℝ) :
    c*(a*x-b*y)+b*(c*y-d*z) = a*c*x-b*d*z ∧
    d*(b*f-a*g)+a*(d*g-c*h) = b*d*f-a*c*h := by
  constructor <;> ring

theorem path_density (j d v : ℝ) :
    d+j*(d+2*v) = (j+1)*d+2*j*v := by ring

theorem cluster_lift {h a ξ F T k l : ℝ}
    (rel : h*F-a*ξ = k) (rot : ξ=h*T+l) :
    h*(F-a*T)=k+a*l := by rw [rot] at rel; rw [← rel]; ring

theorem representative_diff {g x y u m n p q r t : ℝ}
    (left : m*(g*x-u)=p+r) (right : n*(g*y-u)=q+t) :
    m*n*g*(x-y)-(n*p-m*q) = n*r-m*t := by
  calc
    _ = n*(m*(g*x-u)-p)-m*(n*(g*y-u)-q) := by ring
    _ = _ := by rw [left,right]; ring

theorem subcover {s A B H C : ℝ}
    (hs : 0 ≤ s) (ha : 40*s < A) (hb : 40*s < B)
    (lh : 15*s < H) (hc : H-C ≤ B-22*s) :
    H-C+16*s-B ≤ -6*s ∧ H-2*s > 0 ∧
    14*s-B-A < -(14*s) ∧ 14*s+16*s-B-A < 0 ∧ 6*s < H := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem discard_incidence {s h A c : ℝ} (hs : 0 < s) (hc : c ≤ s) :
    c+h+A-5*s < A-2*s+h-s := by linarith

theorem overlap_count {p h s z : ℝ} (hp : s < p)
    (lower : 2*(p+h-s) ≤ h+max (p+h-s) (2*p+z)) :
    h-2*s ≤ z := by
  rcases max_choice (p+h-s) (2*p+z) with e|e <;> rw [e] at lower <;> linarith

theorem compress_pressure (A B H s : ℝ) :
    14*s + (14*s-B-A) - (H+12*s) = 16*s-B-A-H := by ring

theorem cap_three {y d m a : ℝ}
    (defn : d=3*y-1) (lo : 1/3 < y)
    (lm : 0 < m) (la : y/3 ≤ a) (ha : 4*a < 21*(1-y)/20) :
    d < 46/143 ∧ 4*y+6*d < 37/10 ∧ a < 21*y/40 ∧ 0 < d*m := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · exact mul_pos (by linarith) lm

theorem linear_loss {s d : ℝ} (h : s*d ≤ 37/10) :
    13*11*9*(5*s)*d < 25000 := by linarith

theorem chain_cut {y m a : ℝ} (hy : y > 1/3) (hm : m < y/3)
    (ha : a ≤ y/3+m) : a < 2*y/3 ∧ 3*(y-a)-a > 1/9 := by
  constructor <;> linarith

theorem curve_specializations :
    (3*(2/5:ℝ)-1)/500000 = 1/2500000 ∧
    (3*((1/3:ℝ)+1/100)-1)/500000 = 3/50000000 := by
  constructor <;> linarith

#print axioms walk_join
#print axioms path_density
#print axioms cluster_lift
#print axioms representative_diff
#print axioms subcover
#print axioms discard_incidence
#print axioms overlap_count
#print axioms compress_pressure
#print axioms cap_three
#print axioms linear_loss
#print axioms chain_cut
#print axioms curve_specializations

end PrimeWindowRefinement
