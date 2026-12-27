import QuadraticFormsAndSpinorGenera.Reflection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Rotor

open Matrix Ternary

variable {p : ℕ} [Fact p.Prime]

/-- Image of m times the first basis vector in the companion lattice.
When primitive is true at least one coordinate must be a unit. -/
def Column (A : Space ℚ_[p]) (m : ℕ) (primitive : Bool) : Prop :=
  ∃ x y z : ℤ_[p], m*A 0 0 = x ∧ m*A 1 0 = y ∧ m*A 2 0 = 4*z ∧
    (primitive = true → IsUnit x ∨ IsUnit y ∨ IsUnit z)

/-- The three companion basis vectors have integral image coordinates.
For determinant one this also implies preservation by the inverse. -/
def Integral (A : Space ℚ_[p]) : Prop :=
  ∃ x y z u v w l m n : ℤ_[p], A 0 0 = x ∧ A 1 0 = y ∧ A 2 0 = 4*z ∧
    A 0 1 = u ∧ A 1 1 = v ∧ A 2 1 = 4*w ∧
    4*A 0 2 = l ∧ 4*A 1 2 = m ∧ A 2 2 = n

theorem from_num {a b c d t : ℚ_[p]} (ht : t ≠ 0) (he : t = norm a b c d) :
    ∃ A : Space ℚ_[p], ReflectionNorm A t ∧ num a b c d = t • A := by
  let A := t⁻¹ • num a b c d
  have h : num a b c d = t • A := by
    unfold A
    rw [smul_smul,mul_inv_cancel₀ ht,one_smul]
  exact ⟨A,(reflection_iff _ _).mp ⟨ht,a,b,c,d,he.symm,h⟩,h⟩

theorem first_entries {a b c d t : ℚ_[p]} {A : Space ℚ_[p]}
    (h : num a b c d = t • A) :
    a^2+b^2-c^2-d^2=t*A 0 0 ∧ 2*(b*c+a*d)=t*A 1 0 ∧ 2*(b*d-a*c)=t*A 2 0 :=
  ⟨congrFun (congrFun h 0) 0,congrFun (congrFun h 1) 0,congrFun (congrFun h 2) 0⟩

theorem column_iff {a b c d t : ℚ_[p]} {A : Space ℚ_[p]} {m : ℕ} {x y z : ℤ_[p]}
    (ht : t ≠ 0) (h : num a b c d = t • A) :
    (m*A 0 0 = x ∧ m*A 1 0 = y ∧ m*A 2 0 = 4*z) ↔
    (t*x = m*(a^2+b^2-c^2-d^2) ∧ t*y = m*(2*(b*c+a*d)) ∧ 4*t*z = m*(2*(b*d-a*c))) := by
  obtain ⟨hu,hv,hw⟩ := first_entries h
  rw [hu,hv,hw]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linear_combination -t*h₁,by linear_combination -t*h₂,
      by linear_combination -t*h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨mul_left_cancel₀ ht (by linear_combination -h₁),
      mul_left_cancel₀ ht (by linear_combination -h₂),
      mul_left_cancel₀ ht (by linear_combination -h₃)⟩

theorem transport_reflections (m : ℕ) (t : ℚ_[p]) :
    Transport m t ↔ ∃ A : Space ℚ_[p], ReflectionNorm A t ∧ Column A m false := by
  constructor
  · rintro ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz⟩
    obtain ⟨A,hA,hn⟩ := from_num (a:=a) (b:=b) (c:=c) (d:=d) ht he
    obtain ⟨hu,hv,hw⟩ := (column_iff (m:=m) (x:=x) (y:=y) (z:=z) ht hn).mpr ⟨hx,hy,hz⟩
    exact ⟨A,hA,x,y,z,hu,hv,hw,by simp⟩
  · rintro ⟨A,hA,x,y,z,hu,hv,hw,_⟩
    obtain ⟨ht,a,b,c,d,he,hn⟩ := (reflection_iff _ _).mpr hA
    exact ⟨ht,a,b,c,d,he.symm,x,y,z,(column_iff ht hn).mp ⟨hu,hv,hw⟩⟩

theorem relative_reflections (t : ℚ_[p]) :
    Relative t ↔ ∃ A : Space ℚ_[p], ReflectionNorm A t ∧ Column A 1 false := by
  rw [← transport_reflections]
  simp [Transport,Relative]

theorem primitive_reflections (m : ℕ) (t : ℚ_[p]) :
    PrimitiveTransport m t ↔ ∃ A : Space ℚ_[p], ReflectionNorm A t ∧ Column A m true := by
  constructor
  · rintro ⟨ht,a,b,c,d,he,x,y,z,hx,hy,hz,hp'⟩
    obtain ⟨A,hA,hn⟩ := from_num (a:=a) (b:=b) (c:=c) (d:=d) ht he
    obtain ⟨hu,hv,hw⟩ := (column_iff (m:=m) (x:=x) (y:=y) (z:=z) ht hn).mpr ⟨hx,hy,hz⟩
    exact ⟨A,hA,x,y,z,hu,hv,hw,fun _ ↦ hp'⟩
  · rintro ⟨A,hA,x,y,z,hu,hv,hw,hp'⟩
    obtain ⟨ht,a,b,c,d,he,hn⟩ := (reflection_iff _ _).mpr hA
    obtain ⟨hx,hy,hz⟩ := (column_iff (m:=m) (x:=x) (y:=y) (z:=z) ht hn).mp ⟨hu,hv,hw⟩
    exact ⟨ht,a,b,c,d,he.symm,x,y,z,hx,hy,hz,hp' rfl⟩

theorem integral_iff {a b c d t : ℚ_[p]} {A : Space ℚ_[p]}
    (ht : t ≠ 0) (h : num a b c d = t • A) :
    Integral A ↔ ∃ x y z u v w l m n : ℤ_[p],
      t*x = a^2+b^2-c^2-d^2 ∧ t*y = 2*(b*c+a*d) ∧ 4*t*z = 2*(b*d-a*c) ∧
      t*u = 2*(b*c-a*d) ∧ t*v = a^2-b^2+c^2-d^2 ∧ 4*t*w = 2*(c*d+a*b) ∧
      t*l = 8*(b*d+a*c) ∧ t*m = 8*(c*d-a*b) ∧ t*n = a^2-b^2-c^2+d^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := first_entries h
  have h₄ : 2*(b*c-a*d) = t*A 0 1 := congrFun (congrFun h 0) 1
  have h₅ : a^2-b^2+c^2-d^2 = t*A 1 1 := congrFun (congrFun h 1) 1
  have h₆ : 2*(c*d+a*b) = t*A 2 1 := congrFun (congrFun h 2) 1
  have h₇ : 2*(b*d+a*c) = t*A 0 2 := congrFun (congrFun h 0) 2
  have h₈ : 2*(c*d-a*b) = t*A 1 2 := congrFun (congrFun h 1) 2
  have h₉ : a^2-b^2-c^2+d^2 = t*A 2 2 := congrFun (congrFun h 2) 2
  have h₇' : 8*(b*d+a*c) = t*(4*A 0 2) := by linear_combination 4*h₇
  have h₈' : 8*(c*d-a*b) = t*(4*A 1 2) := by linear_combination 4*h₈
  have h₃' (z : ℤ_[p]) : 4*t*z = t*(4*z) := by ring
  simp only [Integral,h₁,h₂,h₃,h₄,h₅,h₆,h₇',h₈',h₉,h₃',mul_right_inj' ht]
  simp only [eq_comm]

theorem stabilizer_reflections (t : ℚ_[p]) :
    Rotation t ↔ ∃ A : Space ℚ_[p], ReflectionNorm A t ∧ Integral A := by
  constructor
  · rintro ⟨ht,a,b,c,d,he,h⟩
    obtain ⟨A,hA,hn⟩ := from_num (a:=a) (b:=b) (c:=c) (d:=d) ht he
    exact ⟨A,hA,(integral_iff ht hn).mpr h⟩
  · rintro ⟨A,hA,h⟩
    obtain ⟨ht,a,b,c,d,he,hn⟩ := (reflection_iff _ _).mpr hA
    exact ⟨ht,a,b,c,d,he.symm,(integral_iff ht hn).mp h⟩

theorem integral_inverse {A : Space ℚ_[p]} (h : proper A) (hv : Integral A) : Integral Aᵀ := by
  obtain ⟨x,y,z,u,v,w,l,m,n,hx,hy,hz,hu,hh,hw,_,_,hn⟩ := hv
  refine ⟨x,u,y*w-v*z,y,v,u*z-x*w,16*z,16*w,n,hx,hu,?_,hy,hh,?_,?_,?_,hn⟩
  · rw [← adjoint h,adjugate_fin_three]
    simp [hy,hw,hh,hz]
    ring
  · rw [← adjoint h,adjugate_fin_three]
    simp [hx,hw,hu,hz]
    ring
  · rw [transpose_apply,hz,PadicInt.coe_mul,
      show ((16 : ℤ_[p]) : ℚ_[p]) = 16 by simpa using PadicInt.coe_natCast (p := p) 16]
    ring
  · rw [transpose_apply,hw,PadicInt.coe_mul,
      show ((16 : ℤ_[p]) : ℚ_[p]) = 16 by simpa using PadicInt.coe_natCast (p := p) 16]
    ring

def crossing (F : Type*) [Field F] : Space F := reflect 1 1 1 * reflect 1 0 0

theorem crossing_norm {F : Type*} [Field F] [NeZero (3:F)] :
    code (crossing F) 3 := by
  have h₃ : lengthSq (1:F) 1 1 = 3 := by unfold lengthSq; ring
  have h₁ : lengthSq (1:F) 0 0 = 1 := by simp [lengthSq]
  have h := pair_code (x := (1:F)) (y:=1) (z:=1) (by rw [h₃]; exact NeZero.ne _)
    (u := (1:F)) (v:=0) (w:=0) (by rw [h₁]; exact one_ne_zero)
  rw [h₃,h₁,mul_one] at h
  exact h

theorem crossing_action {F : Type*} [Field F] [NeZero (3:F)] (a b c : F) :
    (3:F) • (crossing F *ᵥ ![a,b,4*c]) =
      ![-a-2*b-8*c,2*a+b-8*c,2*a-2*b+4*c] := by
  have h₃ : lengthSq (1:F) 1 1 = 3 := by unfold lengthSq; ring
  have h₁ : lengthSq (1:F) 0 0 = 1 := by simp [lengthSq]
  rw [← Matrix.smul_mulVec,crossing,← Matrix.smul_mul,reflect,reflect,h₃,h₁,
    smul_neg,smul_smul,mul_inv_cancel₀ (NeZero.ne _),one_smul,inv_one,one_smul,
    neg_mul_neg,← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;> simp [num,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem transition_invariant :
    proper (crossing ℚ_[2]) ∧ ReflectionNorm (crossing ℚ_[2]) 3 ∧
    ¬ Principal 1 3 := by
  refine ⟨proper_action crossing_norm,(reflection_iff _ _).mp crossing_norm,?_⟩
  rw [principal_test 1 one_ne_zero,Nat.cast_one,mul_one]
  exact three_outside

end Rotor
end QuadraticFormsAndSpinorGenera
