import KugaSatakeCliffordLifting.KscFactor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace KugaSatakeCliffordLifting

open scoped TensorProduct
open QuadraticAlgebra
variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] {d : K}

def firstCoeff (d : K) : Quad d →ₗ[K] K where
  toFun z := z.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lastCoeff (d : K) : Quad d →ₗ[K] K where
  toFun z := z.im
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slice (f : Quad d →ₗ[K] K) : A ⊗[K] Quad d →ₗ[K] A :=
  (TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map LinearMap.id f)

theorem slicePure (f : Quad d →ₗ[K] K) (x : A) (y : Quad d) :
    slice f (x ⊗ₜ[K] y) = f y • x := by simp [slice]

theorem sliceRebuild (x : A ⊗[K] Quad d) :
    (slice (firstCoeff d) x) ⊗ₜ[K] (1 : Quad d) +
    (slice (lastCoeff d) x) ⊗ₜ[K] (omega : Quad d) = x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, TensorProduct.add_tmul, TensorProduct.add_tmul,
      add_add_add_comm, ha, hb]
  | tmul a b =>
    rw [slicePure, slicePure, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_add]
    exact congrArg (fun y => a ⊗ₜ[K] y) (re_smul_add_im_smul b)

theorem sliceCentral [Algebra.IsCentral K A] (f : Quad d →ₗ[K] K) (x : A ⊗[K] Quad d)
    (h : ∀ y, y*x=x*y) : ∃ c : K, slice f x = c • (1 : A) := by
  have m : slice f x ∈ Subalgebra.center K A := by
    apply Subalgebra.mem_center_iff.mpr
    intro a
    let b := a ⊗ₜ[K] (1 : Quad d)
    have aux (z : A ⊗[K] Quad d) :
        slice f (b*z) = a * slice f z ∧ slice f (z*b) = slice f z * a := by
      induction z using TensorProduct.inductionOn with
      | tmul u v =>
        simp [b, Algebra.TensorProduct.tmul_mul_tmul, slicePure]
      | add u v hu hv =>
        simp only [mul_add, add_mul, map_add, hu, hv, and_self]
    rw [← (aux x).1, ← (aux x).2, h]
  obtain ⟨c,hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out m)
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one _)⟩

def centralAction (e : A ⊗[K] Quad d ≃ₐ[K] B) : Quad d →ₐ[K] B :=
  e.toAlgHom.comp Algebra.TensorProduct.includeRight

theorem centralFaithful [Nontrivial A] (e : A ⊗[K] Quad d ≃ₐ[K] B) :
    Function.Injective (centralAction e) :=
  e.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap K A).injective)

theorem exactCenter [Algebra.IsCentral K A] (e : A ⊗[K] Quad d ≃ₐ[K] B) :
    (centralAction e).range = Subalgebra.center K B := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply Subalgebra.mem_center_iff.mpr
    intro y
    obtain ⟨t,rfl⟩ := e.surjective y
    change e t * e (1 ⊗ₜ[K] x) = e (1 ⊗ₜ[K] x) * e t
    rw [← map_mul, ← map_mul]
    apply congrArg e
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
    | tmul u v => rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, mul_comm v]
  · intro x hx
    obtain ⟨t,rfl⟩ := e.surjective x
    have h (y) : y*t=t*y := e.injective (by
      rw [map_mul, map_mul]; exact Subalgebra.mem_center_iff.mp hx _)
    obtain ⟨a,ha⟩ := sliceCentral (firstCoeff d) t h
    obtain ⟨b,hb⟩ := sliceCentral (lastCoeff d) t h
    refine ⟨a • (1 : Quad d) + b • omega, ?_⟩
    change e (1 ⊗ₜ[K] _) = e t
    apply congrArg e
    have eq := sliceRebuild t
    rwa [ha, hb, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_add] at eq

theorem nonsquareField (hd : ¬IsSquare d) (x : Quad d) (hx : x ≠ 0) : IsUnit x := by
  apply isUnit_iff_norm_isUnit.mpr
  apply isUnit_iff_ne_zero.mpr
  rw [norm_def, zero_mul, zero_mul, add_zero]
  intro h
  by_cases hi : x.im = 0
  · rw [hi, mul_zero, sub_zero, mul_self_eq_zero] at h
    exact hx (QuadraticAlgebra.ext h hi)
  apply hd
  refine ⟨x.re / x.im, ?_⟩
  field_simp
  linear_combination -h

def splitMap (r : K) (hr : r*r=d) : Quad d →ₐ[K] K × K :=
  QuadraticAlgebra.lift ⟨(r,-r), by ext <;> simp [hr]⟩

def splitQuad [CharZero K] (r : K) (hr : r*r=d) (hn : r ≠ 0) : Quad d ≃ₐ[K] K × K := by
  have hs : Function.Surjective (splitMap r hr) := by
    rintro ⟨x,y⟩
    refine ⟨⟨(x+y)/2,(x-y)/(2*r)⟩, ?_⟩
    ext <;> simp [splitMap] <;> field_simp <;> ring
  have eq : Module.finrank K (Quad d) = Module.finrank K (K × K) := by
    rw [Module.finrank_prod, Module.finrank_self]; exact finrank_eq_two _ _
  exact AlgEquiv.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq
    (f := (splitMap r hr).toLinearMap)).mpr hs, hs⟩

def splitProduct [CharZero K] (e : A ⊗[K] Quad d ≃ₐ[K] B) (r : K)
    (hr : r*r=d) (hn : r ≠ 0) : B ≃ₐ[K] A × A :=
  e.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A)
    (splitQuad r hr hn)).trans ((Algebra.TensorProduct.prodRight K K A K K).trans
      (AlgEquiv.prodCongr (Algebra.TensorProduct.rid K K A) (Algebra.TensorProduct.rid K K A))))

end KugaSatakeCliffordLifting
