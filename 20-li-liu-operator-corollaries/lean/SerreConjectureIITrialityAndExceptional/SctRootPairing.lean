import SerreConjectureIITrialityAndExceptional.SctRootMembership

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace SerreConjectureIITrialityAndExceptional.E8

abbrev Vec := Point 8

def dot (x y : Vec) : ℤ := ∑ i, x i * y i

theorem lattice (x : Vec) : IsRoot x ↔
    dot x x = 8 ∧ (4 : ℤ) ∣ (∑ i, x i) ∧ ∃ a : ℤ, ∀ i, (2 : ℤ) ∣ x i - a := by
  constructor
  · rintro (⟨h,g,s⟩ | ⟨h,g,s⟩)
    · exact ⟨g,by omega,0,fun i => by have hi := h i; simp at hi; omega⟩
    · exact ⟨g,by omega,1,fun i => by have hi := h i; simp at hi; omega⟩
  rintro ⟨h,g,a,s⟩
  by_cases ha : a%2 = 0
  · left
    exact ⟨fun i => by have l := s i; simp; omega,h,by omega⟩
  right
  exact ⟨fun i => by have l := s i; simp; omega,h,by omega⟩

theorem dotFour {x y : Vec} (hx : IsRoot x) (hy : IsRoot y) : 4 ∣ dot x y := by
  obtain ⟨_,sx,a,ax⟩ := (lattice x).mp hx
  obtain ⟨_,sy,b,by'⟩ := (lattice y).mp hy
  have d : (4 : ℤ) ∣ ∑ i, (x i - a) * (y i - b) := by
    apply Finset.dvd_sum
    intro i _
    exact mul_dvd_mul (ax i) (by' i)
  have id : dot x y = (∑ i, (x i - a) * (y i - b)) + (∑ i, x i) * b +
      a * (∑ i, y i) - 8 * a * b := by
    simp only [dot, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [id]
  exact dvd_sub (dvd_add (dvd_add d (dvd_mul_of_dvd_left sx _)) (dvd_mul_of_dvd_right sy _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)

theorem normSub (x y : Vec) (k : ℤ) :
    dot (x - k • y) (x - k • y) = dot x x - 2*k*dot x y + k^2*dot y y := by
  simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem positive (x : Vec) : 0 ≤ dot x x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem inner {x y : Vec} (hx : IsRoot x) (hy : IsRoot y) :
    dot x y ∈ ([-8,-4,0,4,8] : List ℤ) := by
  have a := positive (x - (1 : ℤ) • y)
  have b := positive (x - (-1 : ℤ) • y)
  rw [normSub, (lattice x).mp hx |>.1, (lattice y).mp hy |>.1] at a b
  have d := dotFour hx hy
  norm_num at a b ⊢
  omega

end SerreConjectureIITrialityAndExceptional.E8
