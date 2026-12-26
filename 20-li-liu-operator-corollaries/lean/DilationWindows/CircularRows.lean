module
public import LocalGeometry

@[expose] public section
namespace DilationWindows

/-- The two image deficits in a mixed pair belong to the same degree layer. -/
theorem rectangle {n a b U v E e u p l ξ L F steps pairs R : ℝ}
    (joint : n+a+b-U-v ≤ steps)
    (one : 2*steps ≤ pairs+b-l+n+u-2*U-E)
    (image : F ≤ n+u-2*v-e+2*a-p-ξ+L)
    (two : 2*pairs ≤ R+F) :
    n-u+E+2*a+2*b-(2*u+2*v-E-e-p-2*l-ξ+L) ≤ R := by linarith

theorem path_pair {c a b G V D H z p ξ : ℝ}
    (mass : G+V ≤ c+2*a)
    (bound : V ≤ c+2*p+ξ)
    (edges : c+2*a+2*b-H ≤ G+V+D)
    (prod : z ≤ V+4*b-2*D) :
    2*b-H ≤ D ∧ z ≤ c+2*p+ξ+2*H ∧ c+2*a+4*b-2*H ≤ G+V+2*D := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem mixed_envelope {a b u v w p l ξ L E e H z : ℝ}
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hx : 0 ≤ ξ)
    (row : L ≤ max 0 (w-2*v-e+a-p+b-4/5))
    (cost : H=2*u+2*v-E-e-p-2*l-ξ+L)
    (height : z ≤ 6/5+w-2*u+E+2*p+ξ+2*H) :
    (H+p/2+ξ/4 ≤ 2*u+2*v-E-e ∧ z ≤ 6/5+w+2*u+4*v-E-2*e) ∨
    (H+p/2+ξ/4 ≤ 2*u+w+a+b-4/5-E-2*e ∧
      z ≤ 6/5+3*w+2*u+2*(a+b-4/5)-E-4*e) := by
  rcases le_max_iff.mp row with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem first_slot_lift {A B J w e v : ℝ}
    (ord : J ≤ A) (total : J+A+3*B ≤ 0)
    (test : v ≤ w+e+max (-B/2) (J+B)) :
    v ≤ w+e-B/2 := by
  rcases le_max_iff.mp (show v-w-e ≤ max (-B/2) (J+B) by linarith) with h|h <;>
    linarith

theorem target_cases {C n m E W : ℝ}
    (h : C+n+2*m-E ≤ W+max (C+m) (2*m)) :
    n ≤ W+E-m ∨ C+n ≤ W+E := by
  rcases le_total (C+m) (2*m) with h'|h'
  · rw [max_eq_right h'] at h; right; linarith
  · rw [max_eq_left h'] at h; left; linarith

theorem diagonal {H a b z m E n w D : ℝ}
    (deg : 2*b-H ≤ D) (lo : 6/5 ≤ w) (hi : w ≤ z)
    (edges : 2*D ≤ 2*max 0 (2*w-2-a-b)+n+2*(4*b-w)-(4*b-z))
    (diag : n ≤ w+E-m) :
    m-E ≤ 2*H+4*z-4-2*a-2*b ∨ m-E ≤ 2*H+z-6/5 := by
  rcases le_total 0 (2*w-2-a-b) with h|h
  · rw [max_eq_right h] at edges; left; linarith
  · rw [max_eq_left h] at edges; right; linarith

/-- When the graph labels are shorter than the edge labels,
the determinant contribution of one primitive product is retained. -/
theorem differences {H a b g P z E n w C c p ξ : ℝ}
    (load : c+2*a+4*b-2*H ≤ C+w-g+P+n+2*(4*b-w)-(4*b-z))
    (proj : P ≤ max a ((w-g+max 0 (4*a-w))/2))
    (height : z ≤ c+2*p+ξ+2*H) (wh : w ≤ z)
    (diff : C+n ≤ w+E) :
    0 ≤ E-g-a+4*(H+p/2+ξ/4) ∨
    0 ≤ E-3*g/2+4*(H+p/2+ξ/4) ∨
    0 ≤ E-3*g/2+4*(H+p/2+ξ/4)+(z-4*a)/2 := by
  rcases le_max_iff.mp proj with h|h
  · left; linarith
  right
  rcases le_total 0 (4*a-w) with t|t
  · rw [max_eq_right t] at h; left; linarith
  · rw [max_eq_left t] at h; right; linarith

theorem certificate {ι : Type} (S : Finset ι) (h k : ι → ℝ) {gap : ℝ}
    (hn : ∀ i ∈ S, 0 ≤ h i) (kn : ∀ i ∈ S, 0 ≤ k i)
    (balance : gap + ∑ i ∈ S, k i*h i = 0) : gap ≤ 0 := by
  have hs : 0 ≤ ∑ i ∈ S, k i*h i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (kn i hi) (hn i hi)
  linarith

#print axioms rectangle
#print axioms path_pair
#print axioms mixed_envelope
#print axioms first_slot_lift
#print axioms target_cases
#print axioms diagonal
#print axioms differences
#print axioms certificate

end DilationWindows
