import KugaSatakeCliffordLifting.KscPrimitive
import KugaSatakeCliffordLifting.KscKlein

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

abbrev IndexFour := Fin 2 × Fin 2

def labelFour : Fin 4 → IndexFour := ![(0,0),(0,1),(1,0),(1,1)]

def upper (K : Type*) [Field K] : FourMat K →ₗ[K] (Fin 6 → K) where
  toFun A j := A (labelFour (low j)) (labelFour (high j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [CharZero K]

theorem skewUnique (A B : FourMat K) (ha : Aᵀ = -A) (hb : Bᵀ = -B)
    (e : upper K A = upper K B) : A = B := by
  have pairs : ∀ i j : IndexFour, i = j ∨
      (∃ k, i = labelFour (low k) ∧ j = labelFour (high k)) ∨
      ∃ k, j = labelFour (low k) ∧ i = labelFour (high k) := by decide
  have diag (M : FourMat K) (hm : Mᵀ = -M) (i) : M i i = 0 :=
    neg_eq_self.mp (congrArg (fun N : FourMat K => N i i) hm.symm)
  ext i j
  rcases pairs i j with rfl|⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩
  · rw [diag _ ha,diag _ hb]
  · exact congrFun e k
  · change Aᵀ (labelFour (low k)) (labelFour (high k)) = Bᵀ _ _
    rw [ha,hb]
    exact congrArg Neg.neg (congrFun e k)

omit [CharZero K] in
theorem cancelSympl {A B : FourMat K} (e : symplectic K * A = symplectic K * B) : A = B := by
  have h := congrArg (symplectic K * ·) e
  rwa [← mul_assoc,← mul_assoc,(symplecticForm K).2,neg_one_mul,neg_one_mul,neg_inj] at h

variable (D : Orthogonal Q 4) (P : even Q ≃ₐ[K] FourMat K)
  (hp : ∀ x, (P x)ᵀ * symplectic K = symplectic K * P (revE x))
include hp

theorem fixedSpace (x : even Q) (hx : revE x = x) (ht : (P x).trace = 0) :
    ∃ v, x = dualVector D v := by
  let f := (upper K).comp ((LinearMap.mulLeft K (symplectic K)).comp
    (P.toLinearMap.comp (sixSpace D)))
  have hi : Function.Injective f := fun a b h =>
    sixInjective D P (P.injective (cancelSympl (skewUnique _ _ (sixSkew D P hp a)
      (sixSkew D P hp b) h)))
  let := Module.Finite.of_basis D.b
  have hd : Module.finrank K (K × V) = Module.finrank K (Fin 6 → K) := by
    rw [Module.finrank_prod,Module.finrank_self,Module.finrank_eq_card_basis D.b,Module.finrank_pi,
      Fintype.card_fin,Fintype.card_fin]
  obtain ⟨⟨a,v⟩,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
    (upper K (symplectic K * P x))
  have hn : (symplectic K * P x)ᵀ = -(symplectic K * P x) := by
    rw [transpose_mul,(symplecticForm K).1,mul_neg,hp,hx]
  have eq := P.injective (cancelSympl (skewUnique _ _ (sixSkew D P hp (a,v)) hn e))
  rw [← eq,scalarTrace] at ht
  have ha : a = 0 := (mul_eq_zero.mp ht).resolve_right (by norm_num)
  subst a
  refine ⟨v,?_⟩
  rw [← eq]
  change algebraMap K _ 0 + dualVector D v = _
  rw [map_zero,zero_add]

include D in
theorem fiveNormal (u : (CliffordAlgebra Q)ˣ) (a : even Q) (ha : u.val = a.val)
    (ht : revE a * a = 1) : normalizes u := by
  intro v
  let x := a * dualVector D v * revE a
  have h : revE x = x := by
    have er : revE (revE a) = a := Subtype.ext (reverse_reverse _)
    unfold x
    rw [revProduct,revProduct,er,dualFixed,← mul_assoc]
  have e : (P x).trace = 0 := by
    unfold x
    rw [map_mul, map_mul,trace_mul_cycle,← map_mul,ht,map_one,one_mul,dualTrace]
  obtain ⟨w,hw⟩ := fixedSpace D P hp x h e
  have he := congrArg (· * a) hw
  unfold x at he
  rw [mul_assoc,ht,mul_one] at he
  refine ⟨w,?_⟩
  rw [ha]
  apply (volUnit D).isUnit.mul_right_cancel
  rw [mul_assoc,mul_assoc (ι Q w),← volCommutes D a.val,← mul_assoc (ι Q w)]
  exact congrArg Subtype.val he

end KugaSatakeCliffordLifting
