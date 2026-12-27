module
public import QuarticAndSexticTwistsMordell.QstSeventeenFilters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

lemma thue17first (a b : ℤ) (h : 2*a^3-9*a^2*b+15*a*b^2-7*b^3=2) :
    (a=1 ∧ b=0) ∨ (a=3 ∧ b=4) := by
  have hh := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at hh
  have hd := (show ∀ u v : ZMod 4, 2*u^3-9*u^2*v+15*u*v^2-7*v^3=2 → v=0 by
    decide +kernel) a b hh
  obtain ⟨r,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd
  have he : cNorm (-9) 39 (a-3*r,r,0) = 1 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    simp only [cNorm]
    push_cast at *
    linear_combination h
  have hl := cFirst he rfl
  simp only [firstTwo, Prod.mk.injEq] at hl
  omega

lemma thue17second (a b : ℤ) (h : 2*a^3-6*a^2*b+18*a*b^2-2*b^3=2) :
    (a=1 ∧ b=0) ∨ (a=0 ∧ b= -1) ∨ (a=3 ∧ b=26) := by
  have he : cNorm 3 9 (a,-b,0) = 1 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    simp only [cNorm]
    linear_combination h
  have hl := cSecond he rfl
  simp only [firstThree, firstTwo, Prod.mk.injEq] at hl
  omega

lemma thue17third (a b : ℤ) (h : 2*a^3+18*a^2*b+42*a*b^2+38*b^3=2) :
    (a=1 ∧ b=0) ∨ (a= -6 ∧ b=1) := by
  have he : cNorm (-9) 21 (a+6*b,b,0) = 1 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    simp only [cNorm]
    linear_combination h
  have hl := cThird he rfl
  simp only [firstTwo, Prod.mk.injEq] at hl
  omega

lemma thue17fourth (a b : ℤ) (h : 18*a^3+138*a^2*b+354*a*b^2+302*b^3=2) :
    a= -2 ∧ b=1 := by
  have hh := congrArg (Int.cast : ℤ → ZMod 9) h
  push_cast at hh
  have hd := (show ∀ u v : ZMod 9, 18*u^3+138*u^2*v+354*u*v^2+302*v^3=2 →
    3*(u+2*v)=0 by decide +kernel) a b hh
  have hh' : ((↑(3*(a+2*b)):ZMod 9)) = 0 := by push_cast; exact hd
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh'
  obtain ⟨r,hr⟩ : 3 ∣ a+2*b := by omega
  have ha : a = 3*r-2*b := by omega
  rw [ha] at h
  have he : cNorm 5 11 (b+22*r,-9*r,2*r) = 1 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    simp only [cNorm]
    linear_combination h
  have hl := cFourth he (by simp only [cTransform];ring)
  simp only [Prod.mk.injEq] at hl
  omega

lemma thue17excluded (a b : ℤ) (h : 3*a^2*b+3*a*b^2+5*b^3=2) : False := by
  have hh : (3*(2*a+b)^2+17*b^2)*b = 8 := by linear_combination 4*h
  have hb : 0 < b := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 3*(2*a+b)^2+17*b^2) hn]
  have hp : 1 ≤ b := by omega
  nlinarith [sq_nonneg (2*a+b),mul_nonneg
    (show 0 ≤ 3*(2*a+b)^2+17*b^2 by positivity) (show 0 ≤ b-1 by omega)]

theorem thue17_complete : ThueBounds17 := by
  intro c hc a b h
  simp only [forms17,List.mem_cons,List.not_mem_nil,or_false] at hc
  rw [abs_le,abs_le]
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [evalBinary] at h
  · have := thue17first a b (by linear_combination h)
    omega
  · exact (thue17excluded a b (by linear_combination h)).elim
  · have := thue17first (a+b) (-b) (by linear_combination h)
    omega
  · have := thue17second a b (by linear_combination h)
    omega
  · have := thue17third a b (by linear_combination h)
    omega
  · have := thue17fourth a b (by linear_combination h)
    omega
  · have := thue17fourth (a+b) (-b) (by linear_combination h)
    omega
  · have := thue17third (-a-b) b (by linear_combination h)
    omega
  · have := thue17second (a+b) (-b) (by linear_combination h)
    omega

end QuarticAndSexticTwistsMordell
