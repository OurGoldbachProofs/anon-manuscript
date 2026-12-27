import QuadraticFormsAndSpinorGenera.SpinorReciprocity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Rotor

open Matrix

abbrev Space (F : Type*) := Matrix (Fin 3) (Fin 3) F

variable {F : Type*} [Field F]

def norm (a b c d : F) : F := a^2+b^2+c^2+d^2

/-- Numerator of conjugation on pure quaternions. -/
def num (a b c d : F) : Space F :=
  !![a^2+b^2-c^2-d^2, 2*(b*c-a*d), 2*(b*d+a*c);
     2*(b*c+a*d), a^2-b^2+c^2-d^2, 2*(c*d-a*b);
     2*(b*d-a*c), 2*(c*d+a*b), a^2-b^2-c^2+d^2]

def proper (A : Space F) : Prop := Aᵀ*A=1 ∧ A.det=1

def code (A : Space F) (t : F) : Prop :=
  t ≠ 0 ∧ ∃ a b c d, norm a b c d = t ∧ num a b c d = t • A

theorem orthogonal (a b c d : F) :
    (num a b c d)ᵀ*num a b c d = (norm a b c d)^2 • (1 : Space F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [num,norm,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem determinant (a b c d : F) : (num a b c d).det = (norm a b c d)^3 := by
  simp [Matrix.det_fin_three,num,norm]
  ring

theorem proper_action {A : Space F} {t : F} (h : code A t) : proper A := by
  obtain ⟨ht,a,b,c,d,he,hA⟩ := h
  have h₁ := orthogonal a b c d
  have h₂ := determinant a b c d
  rw [he,hA,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq] at h₁
  rw [he,hA,Matrix.det_smul,Fintype.card_fin] at h₂
  exact ⟨(smul_right_injective _ (pow_ne_zero 2 ht)) h₁,
    (mul_left_cancel₀ (pow_ne_zero 3 ht)) (by rwa [mul_one])⟩

theorem adjoint {A : Space F} (h : proper A) : A.adjugate = Aᵀ := by
  calc
    A.adjugate = (Aᵀ*A)*A.adjugate := by rw [h.1,one_mul]
    _ = Aᵀ := by rw [Matrix.mul_assoc,Matrix.mul_adjugate,h.2,one_smul,mul_one]

theorem norm_chart (A : Space F) :
    norm (1+A.trace) (A 2 1-A 1 2) (A 0 2-A 2 0) (A 1 0-A 0 1) =
    1+2*A.trace+2*A.adjugate.trace+(Aᵀ*A).trace := by
  simp [norm,trace_fin_three,Matrix.mul_apply,Fin.sum_univ_three,adjugate_fin_three]
  ring

set_option maxHeartbeats 2500000 in
theorem polynomial_chart (A : Space F) :
    num (1+A.trace) (A 2 1-A 1 2) (A 0 2-A 2 0) (A 1 0-A 0 1) =
      (1+2*A.trace+2*A.adjugate.trace+(Aᵀ*A).trace) • (1 : Space F) +
      (2*(1+A.trace)) • (A-Aᵀ) +
      (2 : F) • (A.adjugate+A.adjugateᵀ+A.trace • (A+Aᵀ) -
      (2*A.adjugate.trace) • (1 : Space F) - A*Aᵀ - Aᵀ*A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply] <;>
    simp [num,Matrix.mul_apply,Fin.sum_univ_three,trace_fin_three,adjugate_fin_three] <;> ring

theorem chart {A : Space F} (h : proper A) (hd : 1+A.trace ≠ 0) [NeZero (2:F)] :
    code A (4*(1+A.trace)) := by
  have he : A*Aᵀ = 1 := by rw [← adjoint h,Matrix.mul_adjugate,h.2,one_smul]
  have hi : (1 : Space F).trace = 3 := by simp
  have h4 : (4:F) ≠ 0 := by
    rw [show (4:F) = 2*2 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  refine ⟨mul_ne_zero h4 hd,1+A.trace,A 2 1-A 1 2,A 0 2-A 2 0,A 1 0-A 0 1,?_,?_⟩
  · rw [norm_chart,adjoint h,trace_transpose,h.1,hi]
    ring
  · rw [polynomial_chart,adjoint h,trace_transpose,h.1,hi,he,transpose_transpose]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Matrix.transpose_apply,smul_eq_mul]
    ring

theorem norm_mul (a b c d e f g h : F) :
    norm (a*e-b*f-c*g-d*h) (a*f+b*e+c*h-d*g) (a*g-b*h+c*e+d*f)
      (a*h+b*g-c*f+d*e) = norm a b c d * norm e f g h := by
  unfold norm
  ring

set_option maxHeartbeats 3000000 in
theorem num_mul (a b c d e f g h : F) :
    num (a*e-b*f-c*g-d*h) (a*f+b*e+c*h-d*g) (a*g-b*h+c*e+d*f)
      (a*h+b*g-c*f+d*e) = num a b c d * num e f g h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [num,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem code_mul {A B : Space F} {s t : F} (hA : code A s) (hB : code B t) :
    code (A*B) (s*t) := by
  obtain ⟨hs,a,b,c,d,ha,hA⟩ := hA
  obtain ⟨ht,e,f,g,h,hb,hB⟩ := hB
  refine ⟨mul_ne_zero hs ht,_,_,_,_,(norm_mul a b c d e f g h).trans
    (congrArg₂ (· * ·) ha hb),?_⟩
  rw [num_mul,hA,hB,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem code_transpose {A : Space F} {s : F} (h : code A s) : code Aᵀ s := by
  obtain ⟨hs,a,b,c,d,ha,hA⟩ := h
  refine ⟨hs,a,-b,-c,-d,by simpa [norm] using ha,?_⟩
  rw [← transpose_smul, ← hA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [num] <;> ring_nf <;> simp

theorem proper_mul {A B : Space F} (hA : proper A) (hB : proper B) : proper (A*B) := by
  constructor
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᵀ,hA.1,one_mul,hB.1]
  · rw [det_mul,hA.2,hB.2,one_mul]

theorem cover [NeZero (2:F)] {A : Space F} (h : proper A) : ∃ t, code A t := by
  have pre (B : Space F) (hb : code B 1) (hn : 1+(B*A).trace ≠ 0) :
      ∃ t, code A t := by
    have hh := proper_action hb
    have hc := code_mul (code_transpose hb) (chart (proper_mul hh h) hn)
    rw [← Matrix.mul_assoc,hh.1,one_mul] at hc
    exact ⟨_,hc⟩
  by_cases h₀ : 1+A.trace ≠ 0
  · exact ⟨_,chart h h₀⟩
  by_cases h₁ : 1+(num 0 1 0 0*A).trace ≠ 0
  · exact pre _ ⟨one_ne_zero,0,1,0,0,by simp [norm],by simp⟩ h₁
  by_cases h₂ : 1+(num 0 0 1 0*A).trace ≠ 0
  · exact pre _ ⟨one_ne_zero,0,0,1,0,by simp [norm],by simp⟩ h₂
  refine pre (num 0 0 0 1) ⟨one_ne_zero,0,0,0,1,by simp [norm],by simp⟩ ?_
  intro h₃
  simp only [trace_fin_three,Matrix.mul_apply,Fin.sum_univ_three] at h₀ h₁ h₂ h₃
  simp [num] at h₁ h₂ h₃
  replace h₀ := not_not.mp h₀
  apply mul_ne_zero (NeZero.ne (2:F)) (NeZero.ne (2:F))
  linear_combination h₀ + h₁ + h₂ + h₃

end Rotor
end QuadraticFormsAndSpinorGenera
