import Mathlib

/-! Nonconstant lines in counting coordinates. A random uniform line is
identified with a standard basis vector, normalized by the square root
of its mass. The frame analysis is carried out before taking norms. -/
namespace AffineShiftedStrip.LineFrame
open Finset Matrix
noncomputable section
set_option maxHeartbeats 800000

variable {ι : Type*}
section
variable [Fintype ι]

def energy (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

theorem energy_nonneg (x : ι → ℂ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_dot (x : ι → ℂ) : (energy x : ℂ) = star x ⬝ᵥ x := by
  simp only [energy,Complex.ofReal_sum,dotProduct,Pi.star_apply,Complex.sq_norm]
  exact sum_congr rfl fun _ _ => by rw [mul_comm,Complex.star_def,Complex.mul_conj]

/-- Pythagoras for compression by any orthogonal projection. -/
theorem compression (P : Matrix ι ι ℂ) (ha : Pᴴ = P) (hi : P*P = P) (x : ι → ℂ) :
    energy x = energy (P *ᵥ x) + energy (x - P *ᵥ x) := by
  have e : star (P *ᵥ x) ⬝ᵥ P *ᵥ x = star x ⬝ᵥ P *ᵥ x := by
    rw [star_mulVec,ha,← dotProduct_mulVec,mulVec_mulVec,hi]
  have e' : star (P *ᵥ x) ⬝ᵥ x = star x ⬝ᵥ P *ᵥ x := by
    rw [star_mulVec,ha,← dotProduct_mulVec]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,energy_dot,star_sub,sub_dotProduct,dotProduct_sub,e,e']
  ring

theorem contract (P : Matrix ι ι ℂ) (ha : Pᴴ = P) (hi : P*P = P) (x : ι → ℂ) :
    energy (P *ᵥ x) ≤ energy x := by
  rw [compression P ha hi x]
  exact le_add_of_nonneg_right (energy_nonneg _)

def uniform (ι : Type*) [Fintype ι] (_i : ι) : ℂ :=
  ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ)

theorem uniform_unit (ι : Type*) [Fintype ι] [Nonempty ι] :
    star (uniform ι) ⬝ᵥ uniform ι = 1 := by
  have hp : 0 < (Fintype.card ι : ℝ) := by positivity
  have he : energy (uniform ι) = 1 := by
    simp only [energy,uniform,Complex.norm_real,Real.norm_eq_abs,abs_inv,inv_pow,sq_abs,
      Real.sq_sqrt hp.le,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  rw [← energy_dot,he,Complex.ofReal_one]

end

variable [DecidableEq ι]

def perp (o : ι → ℂ) : Matrix ι ι ℂ := 1 - vecMulVec o (star o)

theorem selfAdjoint (o : ι → ℂ) : (perp o)ᴴ = perp o := by
  rw [perp,conjTranspose_sub,conjTranspose_one,conjTranspose_vecMulVec,star_star]

variable [Fintype ι]

theorem projector {o : ι → ℂ} (ho : star o ⬝ᵥ o = 1) : perp o * perp o = perp o := by
  rw [perp,sub_mul,one_mul,mul_sub,vecMulVec_mul_vecMulVec,ho,one_smul,mul_one,sub_self,
    sub_zero]

theorem kill_constant {o : ι → ℂ} (ho : star o ⬝ᵥ o = 1) : perp o *ᵥ o = 0 := by
  rw [perp,sub_mulVec,one_mulVec,vecMulVec_mulVec,ho,MulOpposite.op_one,one_smul,sub_self]

def frame (o : ι → ℂ) (i : ι) : ι → ℂ := perp o *ᵥ Pi.single i 1

theorem tight_frame {o : ι → ℂ} (ho : star o ⬝ᵥ o = 1) :
    ∑ i, vecMulVec (frame o i) (star (frame o i)) = perp o := by
  calc
    _ = perp o * (perp o)ᴴ := by
      ext i j
      simp only [Matrix.sum_apply,frame,mulVec_single_one,vecMulVec_apply,Pi.star_apply,col,Matrix.transpose_apply,Matrix.mul_apply,
        conjTranspose_apply]
    _ = _ := by rw [selfAdjoint,projector ho]

def analyze (o x : ι → ℂ) (i : ι) := star (frame o i) ⬝ᵥ x

theorem analyze_eq (o x : ι → ℂ) : analyze o x = perp o *ᵥ x := by
  calc
    _ = (perp o)ᴴ *ᵥ x := by
      funext i
      simp only [analyze,frame,mulVec_single_one,dotProduct,mulVec,Pi.star_apply,col,Matrix.transpose_apply,
        conjTranspose_apply]
    _ = _ := by rw [selfAdjoint]

theorem isometry {o x : ι → ℂ} (hx : star o ⬝ᵥ x = 0) :
    energy (analyze o x) = energy x := by
  rw [analyze_eq,perp,sub_mulVec,one_mulVec,vecMulVec_mulVec,hx,MulOpposite.op_zero,zero_smul,
    sub_zero]

theorem reconstruct {o : ι → ℂ} (ho : star o ⬝ᵥ o = 1) (x : ι → ℂ) :
    perp o *ᵥ analyze o x = perp o *ᵥ x := by
  rw [analyze_eq,mulVec_mulVec,projector ho]

end
end AffineShiftedStrip.LineFrame
