import KugaSatakeCliffordLifting.KscFiveVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open CliffordAlgebra
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {Q : QuadraticForm K V} {R : QuadraticForm K W}
open Matrix
variable [CharZero K] (D : Orthogonal Q 4) (P : even Q ≃ₐ[K] FourMat K)

omit [CharZero K] in
theorem antiDual (i j : Fin 5) (h : i ≠ j) :
    dualVector D (D.b i) * dualVector D (D.b j) =
      -(dualVector D (D.b j) * dualVector D (D.b i)) := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul,Subalgebra.coe_neg,dualVal,mul_assoc]
  rw [volCommutes,volCommutes D (ι Q (D.b i) * _),← mul_assoc,← mul_assoc,← mul_assoc,
    ι_mul_ι_comm_of_isOrtho (D.orth _ _ h),neg_mul,neg_mul]
  simp only [mul_assoc]

theorem dualTraceBasis (i : Fin 5) : (P (dualVector D (D.b i))).trace = 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  let x := dualVector D (D.b i)
  let y := dualVector D (D.b j)
  have hu : IsUnit y.val := (isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr (D.regular j))).mul
    (volUnit D).isUnit
  have hi : Function.Injective (LinearMap.mulLeft K y) := by
    intro a b e
    exact Subtype.ext (hu.mul_left_cancel (congrArg Subtype.val e))
  let := Module.finite_of_finrank_pos (show 0 < Module.finrank K (even Q) by
    rw [evenDimension D.b _ (D.regular 0)]; decide)
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
  change y*z = 1 at hz
  have eq : z*y=1 := hi (show y*(z*y) = y*1 by rw [← mul_assoc,hz,one_mul,mul_one])
  have h : y*x = -(x*y) := antiDual D j i hj
  have e := Matrix.trace_mul_comm (P y) (P (x*z))
  rw [← map_mul,← map_mul,← mul_assoc,h,neg_mul,mul_assoc,hz,mul_one,mul_assoc,eq,mul_one,
    map_neg,trace_neg] at e
  exact neg_eq_self.mp e

theorem dualTrace (v : V) : (P (dualVector D v)).trace = 0 := by
  rw [← D.b.sum_repr v]
  simp only [map_sum,map_smul,Matrix.trace_sum,Matrix.trace_smul,dualTraceBasis,smul_zero,Finset.sum_const_zero]

def sixSpace : K × V →ₗ[K] even Q :=
  (Algebra.linearMap K (even Q)).comp (LinearMap.fst K K V) + (dualVector D).comp (LinearMap.snd K K V)

theorem scalarTrace (c : K) (v : V) : (P (sixSpace D (c,v))).trace = c*4 := by
  change (P (algebraMap K _ c + dualVector D v)).trace = _
  rw [map_add,trace_add,dualTrace,add_zero,Algebra.algebraMap_eq_smul_one,map_smul,map_one,
    trace_smul,trace_one]
  norm_num

include P in
theorem sixInjective : Function.Injective (sixSpace D) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨c,v⟩ e
  have h := scalarTrace D P c v
  rw [e,map_zero,trace_zero] at h
  have hc : c = 0 := by linear_combination -h/4
  subst c
  change algebraMap K (even Q) 0 + dualVector D v = 0 at e
  rw [map_zero,zero_add] at e
  have hv : v = 0 := by
    apply faithful Q
    apply (volUnit D).isUnit.mul_right_cancel
    rw [← dualVal,e,map_zero,zero_mul]
    rfl
  exact Prod.ext rfl hv

variable (hp : ∀ x, (P x)ᵀ * symplectic K = symplectic K * P (revE x))
include hp

omit [CharZero K] in
theorem sixSkew (x : K × V) :
    (symplectic K * P (sixSpace D x))ᵀ = -(symplectic K * P (sixSpace D x)) := by
  have e : revE (sixSpace D x) = sixSpace D x := by
    have add (a b : even Q) : revE (a+b) = revE a + revE b := Subtype.ext (map_add reverse _ _)
    change revE (algebraMap K _ x.1 + dualVector D x.2) = _
    rw [add,dualFixed,show revE (algebraMap K (even Q) x.1) = algebraMap K (even Q) x.1
      from Subtype.ext (reverse.commutes _)]
    rfl
  rw [transpose_mul,(symplecticForm K).1,mul_neg,hp,e]

end KugaSatakeCliffordLifting
