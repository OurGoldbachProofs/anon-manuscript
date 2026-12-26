import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TensorRigidity.CrossingCost

def Affordable (a b t u c g : Nat) : Prop :=
  u+c ≤ t ∨ u+c ≤ g ∨ 2*u+c ≤ a ∨ u+2*c ≤ b

theorem count_forms {a b t u c g l m p i j : Nat}
    (h : Affordable a b t u c g)
    (ht : m+t ≤ l) (hg : p+g ≤ l)
    (ha : i+a ≤ l+u)
    (hb : j+b ≤ l+c) :
    u+c+min (min m p) (min i j) ≤ l := by
  unfold Affordable at h
  omega

theorem line_case {a b t u c g z h : Nat}
    (hba : b ≤ a) (ha : a ≤ 6) (hz : 8 ≤ z)
    (he : h+b = z) (hm : 2 ≤ t)
    (hf : t*h+c ≤ z) (hg : h*u ≤ g)
    (hu : t = 2 → u ≤ 1) :
    Affordable a b t u c g := by
  unfold Affordable
  have hh : 2 ≤ h := by omega
  have hu2 := Nat.mul_le_mul_right u hh
  by_cases h2 : t = 2
  · subst t
    have := hu rfl
    omega
  · have h3 : 3 ≤ t := by omega
    have := Nat.mul_le_mul_right h h3
    omega

theorem line_case_eight {a b t u c g z h : Nat}
    (hba : b ≤ a) (ha : a ≤ 7) (hz : 9 ≤ z)
    (he : h+b = z) (hm : 2 ≤ t)
    (hf : t*h+c ≤ z) (hg : h*u ≤ g)
    (hu : t = 2 → u ≤ 1) :
    Affordable a b t u c g := by
  unfold Affordable
  have hh : 2 ≤ h := by omega
  have hu2 := Nat.mul_le_mul_right u hh
  by_cases h2 : t = 2
  · subst t
    have := hu rfl
    omega
  · have h3 : 3 ≤ t := by omega
    have := Nat.mul_le_mul_right h h3
    omega

theorem two_planes {a b l z h : Nat}
    (hba : b ≤ a) (hal : a+2 ≤ l) (hl : l ≤ 7) (hz : 8 ≤ z)
    (he : h+b = z) (hd : 2*h ≤ z) (heq : 2*h = z → l = 4) :
    a = 5 ∧ b = 5 ∧ l = 7 ∧ (z = 8 ∨ z = 9) := by
  omega

theorem spill {z h f₄ f₅ : Nat} (hz : 8 ≤ z) (he : h+5 = z)
    (hd : 2*h ≤ f₄) (hi : f₄ < f₅) (hp : f₅ < z) :
    z = 8 ∧ h = 3 ∧ f₄ = 6 ∧ f₅ = 7 := by
  omega

theorem new_support {u i j k : Nat} (h₁ : i ≤ 3) (h₂ : j ≤ 3)
    (hi : 2 ≤ k) (hs : u+k ≤ i+j) :
    Affordable 5 5 5 u 1 0 := by
  unfold Affordable
  omega

theorem intersection_line {z b h f e : Nat}
    (hb : b ≤ 4) (hz : 8 ≤ z) (he : h+b = z)
    (hs : 2*h ≤ f+e) (hp : f < z) (hu : 2*e < h) :
    b = 4 ∧ (z = 8 ∨ z = 9) ∧ f+1 = z ∧ e+7 = z := by
  omega

theorem small_contraction {l a b t s u c : Nat}
    (hl : 6 ≤ l) (ha : a ≤ 3) (hb : b ≤ a)
    (hker : t+a = s+l) (hs : 1 ≤ s ∧ s < a)
    (hu : 2*u ≤ s*(s+1)) (hc : c < b) :
    Affordable a b t u c 0 := by
  have hs2 : s = 1 ∨ s = 2 := by omega
  unfold Affordable
  rcases hs2 with h | h <;> subst s <;> omega

theorem eight_gap : ¬ Affordable 6 6 4 2 3 3 := by
  unfold Affordable
  omega

end TensorRigidity.CrossingCost
