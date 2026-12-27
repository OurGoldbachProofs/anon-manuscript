import KugaSatakeCliffordLifting.KscFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open scoped TensorProduct
variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] {n : ℕ}

structure Factor (F : Frame K A n) (B : Type*) [Ring B] [Algebra K B] where
  hom : B →ₐ[K] A
  contains : ∀ j, F.e j ∈ hom.range
  natural : ∀ z : A, (∀ j, Commute z (F.e j)) → ∀ b, Commute z (hom b)
  size : Module.finrank K B = 2^n

abbrev Quad (a : K) := QuadraticAlgebra K a 0

def oneFactor (F : Frame K A 1) : Factor F (Quad (F.q 0)) where
  hom := QuadraticAlgebra.lift ⟨F.e 0, by rw [F.sq, zero_smul, add_zero]⟩
  contains i := by
    fin_cases i
    rw [QuadraticAlgebra.range_lift]
    exact Algebra.self_mem_adjoin_singleton _ _
  natural z h b := ((Commute.one_right z).smul_right b.re).add_right ((h 0).smul_right b.im)
  size := by rw [QuadraticAlgebra.finrank_eq_two, pow_one]

abbrev quaternionBlock (F : Frame K A (n+2)) := Quat (F.q 0) (F.q (second n))

def twoFactor (F : Frame K A 2) : Factor F (quaternionBlock F) where
  hom := (block F).liftHom
  contains j := by
    fin_cases j
    · exact (blockContains F).1
    · exact (blockContains F).2
  natural z h := commuteBlock F z (h _) (h _)
  size := by exact QuaternionAlgebra.finrank_eq_four _ _ _

variable (F : Frame K A (n+2)) (G : Factor (shrink F) B)

def joined : quaternionBlock F ⊗[K] B →ₐ[K] A :=
  Algebra.TensorProduct.lift (block F).liftHom G.hom fun x y =>
    G.natural _ (fun j => (commuteBlock F _ (commuteI F j) (commuteJ F j) x).symm) y

theorem leftRange : (block F).liftHom.range ≤ (joined F G).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨x ⊗ₜ[K] 1, by simp [joined]⟩

theorem rightRange : G.hom.range ≤ (joined F G).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨1 ⊗ₜ[K] x, by simp [joined, QuaternionAlgebra.Basis.lift_one]⟩

def extendFactor : Factor F (quaternionBlock F ⊗[K] B) where
  hom := joined F G
  contains j := by
    have hi := leftRange F G (blockContains F).1
    have hj := leftRange F G (blockContains F).2
    refine Fin.cases hi (fun k => ?_) j
    refine Fin.cases hj (fun m => ?_) k
    have hk : (block F).k ∈ (joined F G).range := by
      rw [← (block F).i_mul_j]
      exact mul_mem hi hj
    have hm := mul_mem hk (rightRange F G (G.contains m))
    change (block F).k * ((block F).k * axis F m) ∈ (joined F G).range at hm
    rw [← mul_assoc, blockSquare, smul_mul_assoc, one_mul] at hm
    have e := (joined F G).range.smul_mem hm (twist F)⁻¹
    rw [inv_smul_smul₀ (twistNZ F)] at e
    exact e
  natural z h t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
    | tmul x y =>
      rw [joined, Algebra.TensorProduct.lift_tmul]
      exact (commuteBlock F z (h _) (h _) x).mul_right
        (G.natural z (fun j => ((h _).mul_right (h _)).mul_right (h _)) y)
  size := by
    rw [Module.finrank_tensorProduct, G.size,
      show Module.finrank K (quaternionBlock F) = 4 from QuaternionAlgebra.finrank_eq_four _ _ _, pow_add, mul_comm]
    rfl

def factorThree (E : Frame K A 3) := extendFactor E (oneFactor (shrink E))
def factorFour (E : Frame K A 4) := extendFactor E (twoFactor (shrink E))
def factorFive (E : Frame K A 5) := extendFactor E (factorThree (shrink E))
def factorSeven (E : Frame K A 7) := extendFactor E (factorFive (shrink E))

end KugaSatakeCliffordLifting
