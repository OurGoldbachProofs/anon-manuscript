import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

-- A homogeneous numerical model. Membership does not assert graph realizability.
def Relaxed (n t p a D J K b F q m v h w g L B j mu c3 y2 U c y u z : ℝ) : Prop :=
  (0 ≤ n ∧ 0 ≤ t ∧ 0 ≤ p ∧ 0 ≤ a ∧ 0 ≤ D ∧ 0 ≤ J ∧ 0 ≤ K ∧ 0 ≤ q ∧
   0 ≤ m ∧ 0 ≤ v ∧ 0 ≤ h ∧ 0 ≤ w ∧ 0 ≤ g ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ j ∧
   0 ≤ mu ∧ 0 ≤ c3 ∧ 0 ≤ y2 ∧ 0 ≤ U ∧ 0 ≤ c ∧ 0 ≤ y ∧ 0 ≤ u ∧ 0 ≤ z) ∧
  (q + v ≤ n ∧ t + q ≤ 3*n ∧ 112*t ≤ 168*n + 280*q + 153*v ∧
   t + c ≤ 3*n ∧ 56*t + 56*v ≤ 168*n + 153*c) ∧
  (q + m ≤ n ∧ v ≤ m ∧ t + v ≤ 3*(q+m) + h + g ∧
   14*t + 8*h + 9*g + 2*mu + y2 ≤ 30*n + 6*q + 12*v + L + B + 2*j ∧
   t + L + h + B ≤ 3*(q+m) + j ∧ t + 8*q + 6*m + v + j + c3 ≤ 10*n ∧
   h + w ≤ v ∧ g ≤ w ∧ L + y2 ≤ g ∧ B ≤ L ∧ j ≤ B ∧
   t + q + U + mu ≤ 3*n ∧ U ≤ q ∧ q + 3*m ≤ 2*n + c3 + v ∧
   n + 2*c3 + v ≤ q + 3*m) ∧
  (p ≤ n ∧ a ≤ p ∧ 3*n + q ≤ 3*p + a ∧ J + K ≤ a ∧
   3*p + 2*a + b + t ≤ 6*n + D ∧
   58*t + 29*J + 22*K + 58*F ≤ 145*p + 29*a ∧
   D ≤ J + K ∧ 30*p ≤ 44*b + 116*F + 14*J + 30*a) ∧
  (y ≤ 2*q ∧ q ≤ y ∧ t + y ≤ 3*n ∧
   t + 21*p + 2*a + z ≤ 24*n + D ∧ u ≤ a ∧ z ≤ u ∧ z ≤ D ∧
   ∃ k l r : ℝ, 0 ≤ k ∧ 0 ≤ l ∧ 0 ≤ r ∧
     3*q + 3*m + c ≤ 3*p + a ∧
     8*t + 8*c ≤ 12*n + 20*q + 12*v + 3*l ∧ t + c + k ≤ 3*(q+m) ∧
     4*t + 4*v + l + r ≤ 12*(q+m) + 9*c + 6*k ∧
     3*t + 3*v + 2*l ≤ 9*(q+m) + 8*c ∧
     3*t + 3*v + 2*r ≤ 9*(q+m) + 6*c + 8*k ∧
     t + v + 2*k + l ≤ 3*(q+m) + 3*c + r ∧
     c ≤ w + h ∧ l ≤ w ∧ c ≤ h + l ∧ k + l ≤ c ∧ r ≤ k)

variable {n t p a D J K b F q m v h w g L B j mu c3 y2 U c y u z : ℝ}

theorem dual_identity :
    44*(6*n + D - (3*p + 2*a + b + t)) +
    2*(145*p + 29*a - (58*t + 29*J + 22*K + 58*F)) +
    44*(J + K - D) + (44*b + 116*F + 14*J + 30*a - 30*p) +
    128*(n-p) = 392*n - 160*t := by ring

theorem dual_bound (r : Relaxed n t p a D J K b F q m v h w g L B j mu c3 y2 U c y u z) :
    160*t + 128*(n-p) + 44*(J+K-D) ≤ 392*n ∧ 20*t ≤ 49*n ∧
    160*t + 128*(n-p) + 44*(J+K-D) + 44*(z-b-18*(n-p)) ≤ 392*n := by
  obtain ⟨_,_,_,⟨hp,_,_,_,hd,hc,ho,hl⟩,_,_,_,he,_⟩ := r
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem four_rows (r : Relaxed n t p a D J K b F q m v h w g L B j mu c3 y2 U c y u z) :
    27*t + 12*(n-q-m) + 2*mu + 3*c3 + y2 ≤ 72*n := by
  obtain ⟨_,_,⟨_,_,hr,hg,hp,hm,_⟩,_⟩ := r
  linarith only [hr,hg,hp,hm]

def Attained (n t : ℝ) : Prop :=
  ∃ p a D J K b F q m v h w g L B j mu c3 y2 U c y u z,
    Relaxed n t p a D J K b F q m v h w g L B j mu c3 y2 U c y u z

set_option maxHeartbeats 900000 in
theorem primal_ray (x : ℝ) (hx : 0 ≤ x) : Attained (1160*x) (2842*x) := by
  refine ⟨1160*x,406*x,290*x,232*x,58*x,116*x,123*x,406*x,754*x,522*x,116*x,
    174*x,58*x,0,0,0,0,0,0,58*x,174*x,522*x,116*x,58*x,?_⟩
  unfold Relaxed
  repeat' apply And.intro
  all_goals try refine ⟨58*x,116*x,0,?_⟩
  repeat' apply And.intro
  all_goals linarith only [hx]

theorem sharp_barrier (r : ℝ) :
    (∀ n t, Attained n t → t ≤ r*n) ↔ 49 ≤ 20*r := by
  constructor
  · intro h
    have e := h _ _ (primal_ray 1 zero_le_one)
    linarith
  · rintro h n t ⟨p,a,D,J,K,b,F,q,m,v,h₀,w,g,L,B,j,mu,c3,y2,U,c,y,u,z,e⟩
    have hs := (dual_bound e).2.1
    have he := mul_le_mul_of_nonneg_right h e.1.1
    linarith only [he,hs]

-- Exact obstruction for the five rows that are derived directly from packings.
theorem packing_saddle :
    ∃ n t q v c : ℕ, 0 < n ∧ 53929*t = 152379*n ∧ q + v ≤ n ∧
      t + q = 3*n ∧ 112*t = 168*n + 280*q + 153*v ∧
      t + c = 3*n ∧ 56*t + 56*v = 168*n + 153*c := by
  exact ⟨53929,152379,9408,35112,9408,by decide⟩

end TuzaTriangleTransversal
