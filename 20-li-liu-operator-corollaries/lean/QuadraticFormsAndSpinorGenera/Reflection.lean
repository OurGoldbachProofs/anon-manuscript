import QuadraticFormsAndSpinorGenera.SpinorRotor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Rotor

open Matrix

variable {F : Type*} [Field F]

def lengthSq (x y z : F) : F := x^2+y^2+z^2

def reflect (x y z : F) : Space F := -((lengthSq x y z)⁻¹ • num 0 x y z)

/-- The usual hyperplane reflection formula, with its denominator cleared. -/
theorem reflection_formula {x y z : F} (h : lengthSq x y z ≠ 0) (u v w : F) :
    lengthSq x y z • (reflect x y z *ᵥ ![u,v,w]) =
    lengthSq x y z • ![u,v,w] - (2*(x*u+y*v+z*w)) • ![x,y,z] := by
  rw [← Matrix.smul_mulVec,reflect,smul_neg,smul_smul,mul_inv_cancel₀ h,one_smul]
  ext i
  fin_cases i <;> simp [num,lengthSq,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem turn_code {x y z : F} (h : lengthSq x y z ≠ 0) :
    code (-reflect x y z) (lengthSq x y z) := by
  refine ⟨h,0,x,y,z,by simp [lengthSq,norm],?_⟩
  rw [reflect,neg_neg,smul_smul,mul_inv_cancel₀ h,one_smul]

theorem pair_code {x y z u v w : F} (h : lengthSq x y z ≠ 0) (h' : lengthSq u v w ≠ 0) :
    code (reflect x y z * reflect u v w) (lengthSq x y z * lengthSq u v w) := by
  simpa only [neg_mul_neg] using code_mul (turn_code h) (turn_code h')

theorem scale_code {A : Space F} {t s : F} (h : code A t) (hs : s ≠ 0) :
    code A (s^2*t) := by
  obtain ⟨ht,a,b,c,d,he,hn⟩ := h
  refine ⟨mul_ne_zero (pow_ne_zero 2 hs) ht,s*a,s*b,s*c,s*d,?_,?_⟩
  · rw [← he]
    unfold norm
    ring
  · rw [← smul_smul,← hn]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [num] <;> ring

variable [NeZero (2:F)]

theorem identity_square {t : F} (h : code (1 : Space F) t) : IsSquare t := by
  obtain ⟨_,a,b,c,d,he,hn⟩ := h
  have ht := congrArg Matrix.trace hn
  simp [trace_fin_three,num] at ht
  have h₄ : (4:F) ≠ 0 := by
    rw [show (4:F) = 2*2 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  refine ⟨a,mul_left_cancel₀ h₄ ?_⟩
  unfold norm at he
  linear_combination -ht-he

theorem same_norm_class {A : Space F} {s t : F} (hs : code A s) (ht : code A t) :
    IsSquare (s*t) := by
  have hh := code_mul (code_transpose hs) ht
  rw [(proper_action hs).1] at hh
  exact identity_square hh

theorem perpendicular (b c d : F) :
    ∃ x y z : F, lengthSq x y z ≠ 0 ∧ b*x+c*y+d*z=0 := by
  by_cases h : b^2+c^2=0
  · by_cases h' : b^2+d^2=0
    · by_cases h'' : c^2+d^2=0
      · have hb : b = 0 := by
          apply sq_eq_zero_iff.mp
          apply mul_left_cancel₀ (NeZero.ne (2:F))
          linear_combination h+h'-h''
        exact ⟨1,0,0,by simp [lengthSq],by simp [hb]⟩
      · exact ⟨0,d,-c,by simpa [lengthSq,add_comm] using h'',by ring⟩
    · exact ⟨d,0,-b,by simpa [lengthSq,add_comm] using h',by ring⟩
  · exact ⟨c,-b,0,by simpa [lengthSq,add_comm] using h,by ring⟩

def ReflectionNorm (A : Space F) (t : F) : Prop :=
  ∃ x y z u v w s : F, lengthSq x y z ≠ 0 ∧ lengthSq u v w ≠ 0 ∧ s ≠ 0 ∧
    A = reflect x y z * reflect u v w ∧ t = s^2*(lengthSq x y z * lengthSq u v w)

theorem reflection_iff (A : Space F) (t : F) : code A t ↔ ReflectionNorm A t := by
  constructor
  · rintro ⟨ht,a,b,c,d,he,ha⟩
    obtain ⟨x,y,z,hv,hd⟩ := perpendicular b c d
    let u := a*x+c*z-d*y
    let v := a*y-b*z+d*x
    let w := a*z+b*y-c*x
    have hs : a*0-b*x-c*y-d*z = 0 := by linear_combination -hd
    have hw : lengthSq u v w = t*lengthSq x y z := by
      have hn := norm_mul a b c d 0 x y z
      rw [hs,he] at hn
      simpa [u,v,w,norm,lengthSq] using hn
    have hw' : lengthSq u v w ≠ 0 := by rw [hw]; exact mul_ne_zero ht hv
    refine ⟨u,v,w,x,y,z,(lengthSq x y z)⁻¹,hw',hv,inv_ne_zero hv,?_,?_⟩
    · have hxy : num 0 x y z = lengthSq x y z • (-reflect x y z) := by
        rw [reflect,neg_neg,smul_smul,mul_inv_cancel₀ hv,one_smul]
      have huv : num 0 u v w = lengthSq u v w • (-reflect u v w) := by
        rw [reflect,neg_neg,smul_smul,mul_inv_cancel₀ hw',one_smul]
      have hh : num 0 u v w = num a b c d * num 0 x y z := by
        rw [← num_mul,hs]
        simp [u,v,w]
      rw [huv,ha,hxy,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hw] at hh
      have hq := (smul_right_injective _ (mul_ne_zero ht hv)) hh
      have hsym : (-reflect x y z)ᵀ = -reflect x y z := by
        rw [reflect,neg_neg,transpose_smul]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [num]
      have hi := (proper_action (turn_code hv)).1
      rw [hsym] at hi
      calc
        A = A * ((-reflect x y z) * (-reflect x y z)) := by rw [hi,mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,← hq,neg_mul_neg]
    · rw [hw]
      field_simp
  · rintro ⟨x,y,z,u,v,w,s,hx,hu,hs,rfl,rfl⟩
    exact scale_code (pair_code hx hu) hs

theorem proper_iff (A : Space F) : proper A ↔ ∃ t, ReflectionNorm A t := by
  simp only [← reflection_iff]
  exact ⟨cover,fun ⟨_,h⟩ ↦ proper_action h⟩

end Rotor
end QuadraticFormsAndSpinorGenera
