import KugaSatakeCliffordLifting.KscGamma
import KugaSatakeCliffordLifting.KscTriality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open Quaternion CliffordAlgebra
variable {K : Type*} [Field K] {d : K}

def plusAct (a : CliffordAlgebra (octForm d)) : Module.End K (Oct K) :=
  (LinearMap.fst K _ _).comp ((cliffAction d a).comp (LinearMap.inl K _ _))

def minusAct (a : CliffordAlgebra (octForm d)) : Module.End K (Oct K) :=
  (LinearMap.snd K _ _).comp ((cliffAction d a).comp (LinearMap.inr K _ _))

theorem preservePlus (a : CliffordAlgebra (octForm d)) (ha : a ∈ even (octForm d))
    (u : Oct K) : (cliffAction d a (u,0)).2 = 0 := by
  induction a, ha using even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, Prod.smul_snd, smul_zero]
  | add x y _ _ hx hy => rw [map_add,LinearMap.add_apply,Prod.snd_add,hx,hy,add_zero]
  | ι_mul_ι_mul x y a _ h =>
    rw [map_mul,map_mul,gammaVector,gammaVector,mul_apply_eq_comp,mul_apply_eq_comp,
      gammaValue,gammaValue]
    simp [h,para,cayley,octStar]

theorem preserveMinus (a : CliffordAlgebra (octForm d)) (ha : a ∈ even (octForm d))
    (v : Oct K) : (cliffAction d a (0,v)).1 = 0 := by
  induction a, ha using even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, Prod.smul_fst, smul_zero]
  | add x y _ _ hx hy => rw [map_add,LinearMap.add_apply,Prod.fst_add,hx,hy,add_zero]
  | ι_mul_ι_mul x y a _ h =>
    rw [map_mul,map_mul,gammaVector,gammaVector,mul_apply_eq_comp,mul_apply_eq_comp,
      gammaValue,gammaValue]
    simp [h,para,cayley,octStar]

theorem actionBlocks (a : CliffordAlgebra (octForm d)) (ha : a ∈ even (octForm d)) (u v : Oct K) :
    cliffAction d a (u,v) = (plusAct a u, minusAct a v) := by
  rw [show (u,v) = (u,(0:Oct K)) + (0,v) by simp, map_add]
  apply Prod.ext
  · rw [Prod.fst_add,preserveMinus a ha,add_zero]; rfl
  · rw [Prod.snd_add,preservePlus a ha,zero_add]; rfl

variable (g : spinGroup (octForm d))

theorem spinBlocks (u v : Oct K) :
    cliffAction d g.val (u,v) = (plusAct g.val u,minusAct g.val v) :=
  actionBlocks _ (spinGroup.mem_even g.property) _ _

theorem spinNorm (s t : DoubleOct K) :
    totalB d (cliffAction d g.val s) (cliffAction d g.val t) = totalB d s t := by
  have h := spinGroup.coe_star_mul_self g
  rw [star_def, spinGroup.involute_eq g.property] at h
  rw [actionAdjoint,← mul_apply_eq_comp,← map_mul,h,map_one,one_apply_eq_self]

theorem halfPairing (u v : Oct K) :
    octB d (plusAct g.val u) (plusAct g.val v) = octB d u v ∧
    octB d (minusAct g.val u) (minusAct g.val v) = octB d u v := by
  constructor
  · have e := spinNorm g (u,0) (v,0)
    rw [spinBlocks,spinBlocks,map_zero] at e
    simpa [totalB] using e
  · have e := spinNorm g (0,u) (0,v)
    rw [spinBlocks,spinBlocks,map_zero] at e
    simpa [totalB] using e

variable [CharZero K]

theorem halfMultiply (x y : Oct K) :
    para d (rho (octForm d) g x) (plusAct g.val y) = minusAct g.val (para d x y) := by
  have e : ι (octForm d) (rho (octForm d) g x) * g.val = g.val * ι (octForm d) x := by
    have h : (g⁻¹).val * g.val = 1 := (spinGroup.toUnits g).inv_val
    rw [rhoConj, mul_assoc _ (g⁻¹).val,h,mul_one]
  have t := congrArg (fun a => cliffAction d a (y,0)) e
  simp only [map_mul,gammaVector,mul_apply_eq_comp,spinBlocks,gammaValue] at t
  exact congrArg Prod.snd t

theorem trialityTensor (x y z : Oct K) :
    trilinear d (rho (octForm d) g x) (plusAct g.val y) (minusAct g.val z) = trilinear d x y z := by
  rw [← tensorB, halfMultiply, (halfPairing g _ _).2, tensorB]

omit [CharZero K] in
theorem halfInverse (u : Oct K) :
    plusAct g.val (plusAct (g⁻¹).val u) = u ∧ minusAct g.val (minusAct (g⁻¹).val u) = u := by
  have h : g.val * (g⁻¹).val = 1 := (spinGroup.toUnits g).val_inv
  have e := congrArg (fun a => cliffAction d a (u,u)) h
  simp only [map_mul, mul_apply_eq_comp, spinBlocks, map_one, one_apply_eq_self, Prod.mk.injEq] at e
  exact e

def spinTriple : related d := by
  let e := rho (octForm d)
  let a : Oct K ≃ₗ[K] Oct K :=
    LinearEquiv.ofLinearMap (e g) (e g⁻¹) (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl) (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  let b : Oct K ≃ₗ[K] Oct K := LinearEquiv.ofLinearMap (plusAct g.val) (plusAct (g⁻¹).val)
    (LinearMap.ext fun u => (halfInverse g u).1)
    (LinearMap.ext fun u => by simpa using (halfInverse g⁻¹ u).1)
  let c : Oct K ≃ₗ[K] Oct K := LinearEquiv.ofLinearMap (minusAct g.val) (minusAct (g⁻¹).val)
    (LinearMap.ext fun u => (halfInverse g u).2)
    (LinearMap.ext fun u => by simpa using (halfInverse g⁻¹ u).2)
  exact ⟨(a,b,c),rhoQuadratic g, fun u => (halfPairing g u u).1,
    fun v => (halfPairing g v v).2,trialityTensor g⟩

end KugaSatakeCliffordLifting
