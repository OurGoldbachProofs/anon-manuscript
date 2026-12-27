import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Kummer
variable {K : Type*} [Field K] [CharZero K]

def branch (second reciprocal : Bool) (x : K) : K :=
  match second,reciprocal with
  | false,false => x^3+(x+7)^2
  | false,true => x+x^2*(1+7*x)^2
  | true,false => x^3-3*(x+1)^2
  | true,true => x-3*x^2*(1+x)^2

def deriv (second reciprocal : Bool) (x : K) : K :=
  match second,reciprocal with
  | false,false => 3*x^2+2*x+14
  | false,true => 196*x^3+42*x^2+2*x+1
  | true,false => 3*x^2-6*x-6
  | true,true => -12*x^3-18*x^2-6*x+1

theorem simple (b i : Bool) (x : K) (h : branch b i x=0) : deriv b i x ≠ 0 := by
  intro e
  apply one_ne_zero (α:=K)
  cases b <;> cases i <;> simp only [branch,deriv] at e h
  · linear_combination ((1117-246*x)*h+(82*x^2-345*x+623)*e)/63455
  · linear_combination ((-47824*x^2-11424*x-684)*h+(11956*x^3+3710*x^2+314*x+185)*e)/185
  · linear_combination ((18*x-51)*h+(-6*x^2+23*x+19)*e)/39
  · linear_combination ((240*x^2+384*x+148)*h+(-60*x^3-126*x^2-70*x+13)*e)/13

omit [CharZero K] in
theorem switch (b : Bool) {x : K} (h : x ≠ 0) :
    branch b true x=x^4*branch b false x⁻¹ := by
  cases b <;> simp only [branch] <;> field_simp

/-- The second slope chart exchanges the two elliptic factors. -/
def Chart (b i j : Bool) (x u r : K) :=
  branch (!b) j u=r^2*branch b i x

theorem smooth (b i j : Bool) (x u r : K) (e : Chart b i j x u r) :
    deriv (!b) j u ≠ 0 ∨ 2*r*branch b i x ≠ 0 ∨ r^2*deriv b i x ≠ 0 := by
  by_cases n : branch (!b) j u=0
  · exact .inl (simple _ _ _ n)
  rw [Chart] at e
  rw [e] at n
  exact .inr (.inl (mul_ne_zero (mul_ne_zero (by norm_num)
    (fun h => left_ne_zero_of_mul n (by simp [h]))) (right_ne_zero_of_mul n)))

omit [CharZero K] in
theorem reciprocal {b i j : Bool} {x u r : K} (e : Chart b i j x u r) (n : r ≠ 0) :
    Chart (!b) j i u x r⁻¹ := by
  simp only [Chart,Bool.not_not] at *
  rw [e,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 n)]

omit [CharZero K] in
theorem resolution (b i j : Bool) (x u r : K) (e : Chart b i j x u r) :
    (r*branch b i x)^2=branch b i x*branch (!b) j u := by
  rw [e]; ring

def Point (K : Type*) [Field K] := ∃ (b i j : Bool) (x u r : K), Chart b i j x u r

theorem point (K : Type*) [Field K] : Point K :=
  ⟨false,true,true,0,0,1,by simp [Chart,branch]⟩

theorem jTest : (-320:ℤ)^3 % 7 ≠ 0 ∧ (-1015280:ℤ) % 7 = 0 ∧
    (-5616:ℤ) % 7 ≠ 0 := by decide

theorem singularDouble :
    branch false true (0:ℚ)=0 ∧ branch true true (0:ℚ)=0 ∧
    deriv false true (0:ℚ)*branch true true 0=0 ∧
    branch false true (0:ℚ)*deriv true true 0=0 := by norm_num [branch,deriv]
end Kummer
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
