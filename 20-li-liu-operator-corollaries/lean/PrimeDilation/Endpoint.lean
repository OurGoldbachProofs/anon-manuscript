module
public import PrimeDilation.Bounds
@[expose] public section
namespace PrimeDilation

/-- L = 2/5 + 2η. The small factors can be added to the largest slot. -/
theorem cap_slots {a b m c d s η : ℝ} (ord : m ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (size : m+a+b+c+d+s = 2) (low : 0 ≤ s) (cap : d+s ≤ 2/5+2*η) :
    b ≤ 2/5+2*η ∧ 2*(a-2/5)+(b-2/5) ≥ -4*η := by
  obtain ⟨_,_,_,_⟩ := ord
  constructor <;> linarith

structure Strip (w u a b h η : ℝ) : Prop where
  base : 0 ≤ w
  mass : 0 ≤ u
  band : w+u < h
  power : 0 ≤ η
  cap₁ : 103*h ≤ 8-12*η
  cap₂ : 270*h ≤ 24-860*η
  lower : 2/5-w/2 ≤ a
  middle : a ≤ b
  upper : b ≤ 2/5+w/3
  limit : b ≤ 2/5+2*η
  sum : -4*η ≤ 2*(a-2/5)+(b-2/5)

theorem strip_rank {w u a b h η r v k R : ℝ} (s : Strip w u a b h η)
    (ht : 1-u ≤ r) (nonneg : 0 ≤ v) (low : a+2*b-u+v ≤ R)
    (count : R ≤ 6/5+w-u+k)
    (ranks : k ≤ 0 ∨ k ≤ 2*a+3*b-2 ∨
      R ≤ k+max (3*a+4*b-2-2*k) (2*a+2*b-k-r)+(a+2*b-k-(4/5-w))) :
    v ≤ w+6/5-a-2*b ∨ v ≤ w+a+b-4/5 ∨ 3*v ≤ 3*w+u+a-2/5 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := s
  rcases ranks with hk|hk|hk
  · left; linarith
  · right; left; linarith
  · right; right
    rcases le_total (3*a+4*b-2-2*k) (2*a+2*b-k-r) with hd|hd
    · rw [max_eq_right hd] at hk
      exfalso; linarith
    · rw [max_eq_left hd] at hk
      linarith

/-- The two paths to the diagonal bound retain the third slot b. -/
structure Near (w u a b h η v H z : ℝ) : Prop extends Strip w u a b h η where
  thin : v ≤ u
  mix : v ≤ w+6/5-a-2*b ∨ v ≤ w+a+b-4/5 ∨ 3*v ≤ 3*w+u+a-2/5
  cost : (H ≤ 2*u+2*v ∧ z ≤ 6/5+w+2*u+4*v) ∨
    (H ≤ 2*u+w+2*(a-2/5) ∧ z ≤ 6/5+3*w+2*u+4*(a-2/5))

theorem strip_sampling {w u a b h η r : ℝ} (s : Strip w u a b h η)
    (ht : 1-u ≤ r) (top : r ≤ 1) :
    2*a < r ∧ 2*(r-a) < 2-a ∧ 2-a < 2*r ∧ 1/5+w+2*u < a ∧
    2*(a+b) < 2 ∧ a+2*b < 17/10 ∧ a+u < 1 ∧ 1/5+w+u < 1/3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := s
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1600000 in
theorem strip_paths {w u a b h η v H z r : ℝ} (s : Near w u a b h η v H z)
    (hr : 1-u ≤ r) :
    H+u < a ∧ z < 2-a ∧ z < 4*a ∧ z-6/5 < a ∧ z < 17/10 ∧
    2*H+(2*z-2-a) < 4/5-w+a ∧ 2*H+z-r < 4/5-w+a ∧
    2*H < 4/5-w ∧ 2*H+2/5-a < 4/5-w ∧
    2*H+z-6/5 < 4/5-w ∧ 2*H+4*z-4-4*a < 4/5-w+a-v := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_⟩,_,mix,env⟩ := s
  rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases mix with m|m|m <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1200000 in
theorem strip_budget {w u a b h η v H z e m : ℝ} (s : Near w u a b h η v H z)
    (price : u+2*e ≤ 1/5+η) (size : 4/5-h+2*(1/5+η) < m) :
    2*H+z-6/5 < m-4*e ∧ 2*H+4*z-4-4*a < m-4*e ∧
    4*e-(4/5-w)+max a (2*a-(4/5-w)/2)-2*a+4*H < 0 := by
  have cap : max a (2*a-(4/5-w)/2) = 2*a-(4/5-w)/2 :=
    max_eq_right (by linarith [s.lower])
  rw [cap]
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_⟩,_,mix,env⟩ := s
  rcases env with ⟨_,_⟩|⟨_,_⟩ <;> rcases mix with h₁|h₁|h₁ <;>
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem first_value :
    (8:ℝ)/103 < 4/45 ∧ (8:ℝ)/103 > 56/845 ∧
    (1:ℝ)/5+2/5-(8/103)/2 = 289/515 ∧
    (89:ℝ)/155-289/515 = 208/15965 ∧ (289:ℝ)/515-8/15 = 43/1545 := by
  norm_num

#print axioms cap_slots
#print axioms strip_rank
#print axioms strip_sampling
#print axioms strip_paths
#print axioms strip_budget
#print axioms first_value
end PrimeDilation
