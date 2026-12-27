import CentralSimpleAlgebrasAndCubics.CyclicFormula
import CentralSimpleAlgebrasAndCubics.CentralTensor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

open TensorProduct

noncomputable section
variable {F : Type*} [Field F] {a b c ω : F}

theorem commute_generators {A : Type*} [Ring A] [Algebra F A]
    (f : Symbol a b ω →ₐ[F] A) (v : A) (hx : Commute v (f (X a b ω)))
    (hy : Commute v (f (Y a b ω))) (w : Symbol a b ω) : Commute v (f w) := by
  obtain ⟨r,hr⟩ := coordinates a b ω w
  rw [← hr,map_sum]
  refine Commute.sum_right _ _ _ ?_
  intro i _
  rw [map_smul,word,map_mul,map_pow,map_pow]
  exact ((hx.pow_right _).mul_right (hy.pow_right _)).smul_right _

theorem cube_tensor {A B : Type*} [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    {u : A} {v : B} (hu : u^3 = algebraMap F _ a) (hv : v^3 = algebraMap F _ b) :
    (u ⊗ₜ[F] v)^3 = algebraMap F _ (a*b) := by
  rw [Algebra.TensorProduct.tmul_pow,hu,hv]
  simp only [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
    tmul_smul, ← smul_tmul',smul_smul, mul_comm b a]

variable (a b c ω)

abbrev TensorSymbol := Symbol a b ω ⊗[F] Symbol a c ω

def mainPair : Symbol a (b*c) ω →ₐ[F] TensorSymbol a b c ω :=
  realize (u := X a b ω ⊗ₜ[F] 1) (v := Y a b ω ⊗ₜ[F] Y a c ω)
    (by rw [Algebra.TensorProduct.tmul_pow, cubeX, one_pow, Algebra.TensorProduct.algebraMap_apply])
    (cube_tensor (cubeY ..) (cubeY ..))
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, braid,smul_tmul'])

def otherPair (ha : a ≠ 0) : Symbol 1 c ω →ₐ[F] TensorSymbol a b c ω :=
  realize (u := a⁻¹ • ((X a b ω ^ 2) ⊗ₜ[F] X a c ω)) (v := 1 ⊗ₜ[F] Y a c ω)
    (by
      have h : (X a b ω ^ 2)^3 = algebraMap F _ (a^2) := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, cubeX, map_pow]
      rw [smul_pow, cube_tensor h (cubeX ..), ← pow_succ, Algebra.algebraMap_eq_smul_one,
        smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 ha), one_smul, map_one])
    (by
      rw [Algebra.TensorProduct.tmul_pow,one_pow,cubeY,Algebra.algebraMap_eq_smul_one,
        tmul_smul,Algebra.algebraMap_eq_smul_one,Algebra.TensorProduct.one_def])
    (by
      rw [mul_smul_comm,smul_mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, braid, tmul_smul,smul_comm])

theorem pair_commute (ha : a ≠ 0) (hw : ω^3 = 1)
    (s : Symbol a (b*c) ω) (t : Symbol 1 c ω) :
    Commute (mainPair a b c ω s) (otherPair a b c ω ha t) := by
  refine commute_generators (A := TensorSymbol a b c ω) (otherPair a b c ω ha) _ ?_ ?_ t
  all_goals
    apply Commute.symm
    refine commute_generators (A := TensorSymbol a b c ω) (mainPair a b c ω) _ ?_ ?_ s
    all_goals
      simp only [mainPair,otherPair,realize_X,realize_Y]
  · apply Commute.smul_left
    rw [commute_iff_eq,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      one_mul,mul_one,← pow_succ,← pow_succ']
  · apply Commute.smul_left
    rw [commute_iff_eq,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      y_mul_xpow, braid, tmul_smul, ← smul_tmul', smul_smul, ← pow_succ', hw, one_smul]
  · simp only [commute_iff_eq,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
  · simp only [commute_iff_eq,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

variable {a b c ω}

def rankTransfer {U V W T : Type*} [Ring U] [Ring V] [Ring W] [Ring T]
    [Algebra F U] [Algebra F V] [Algebra F W] [Algebra F T]
    (f : U →ₐ[F] W ⊗[F] T) (g : V →ₐ[F] W ⊗[F] T)
    (h : ∀ u v, Commute (f u) (g v))
    (su : IsSimpleRing U) (sv : IsSimpleRing V) (cu : Algebra.IsCentral F U)
    (sw : IsSimpleRing W) (st : IsSimpleRing T)
    (u : Module.Basis (Fin 3 × Fin 3) F U) (v : Module.Basis (Fin 3 × Fin 3) F V)
    (w : Module.Basis (Fin 3 × Fin 3) F W) (t : Module.Basis (Fin 3 × Fin 3) F T) :
    (W ⊗[F] T) ≃ₐ[F] (U ⊗[F] V) := by
  let j := Algebra.TensorProduct.lift f g h
  let := Central.simpleTensor F U V
  let := Module.Finite.of_basis u
  let := Module.Finite.of_basis v
  let := Module.Finite.of_basis w
  let := Module.Finite.of_basis t
  have eq : Module.finrank F (U ⊗[F] V) = Module.finrank F (W ⊗[F] T) := by
    rw [Module.finrank_tensorProduct,Module.finrank_tensorProduct,
      Module.finrank_eq_card_basis u,Module.finrank_eq_card_basis v,
      Module.finrank_eq_card_basis w,Module.finrank_eq_card_basis t]
  exact (AlgEquiv.ofBijective j ⟨j.toRingHom.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq
      (f := j.toLinearMap)).mp j.toRingHom.injective⟩).symm

def productEquiv (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    (Symbol a b ω ⊗[F] Symbol a c ω) ≃ₐ[F] (Symbol a (b*c) ω ⊗[F] Symbol 1 c ω) := by
  have hbc := mul_ne_zero hb hc
  exact rankTransfer (U := Symbol a (b*c) ω) (V := Symbol 1 c ω)
    (W := Symbol a b ω) (T := Symbol a c ω)
    (mainPair a b c ω) (otherPair a b c ω ha) (pair_commute a b c ω ha hw.pow_eq_one)
    (simple ha hbc hw) (simple one_ne_zero hc hw) (central ha hbc hw)
    (simple ha hb hw) (simple ha hc hw)
    (basis ha hbc hw) (basis one_ne_zero hc hw) (basis ha hb hw) (basis ha hc hw)

end

end Cyclic
end CentralSimpleAlgebrasAndCubics

