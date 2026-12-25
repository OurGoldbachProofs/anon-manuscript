import TensorRigidity.PencilBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Sharp
open Matrix LinearMap Module

open TensorRigidity.Pencil MvPolynomial

variable {K F m J : Type} [Field K] [Field F] [Fintype m] [Fintype J] [DecidableEq J]

def CommonSupport (T : Matrix m (J → m) K) : Prop :=
  ∀ j : J, LinearMap.range (Separate.swapFirst (peel j T)).mulVecLin =
    LinearMap.range (peel j T).mulVecLin

theorem common_of_transitive (T : Matrix m (J → m) K) (h : TransitiveSlots T) :
    CommonSupport T := fun j => peel_support j T h

def tailPower (J : Type) [Fintype J] (x : m → F) (t : J → m) : F := ∏ j, x (t j)

/-- A left annihilator kills every slice in every position. Contracting
all tail positions by it thus yields a right annihilator. -/
theorem tail_zero [Nonempty J] (g : K →+* F) (T : Matrix m (J → m) K)
    (hs : CommonSupport T) (x : m → F) (h : x ᵥ* T.map g = 0) :
    T.map g *ᵥ tailPower J x = 0 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  funext a
  let E := Equiv.piSplitAt j (fun _ => m)
  have hz (u : {l : J // l ≠ j} → m) :
      ∑ i, g (T a (E.symm (i,u))) * x i = 0 := by
    have hm : (Separate.swapFirst (peel j T)).col (a,u) ∈
        LinearMap.range (peel j T).mulVecLin := by
      rw [← hs j, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨(a,u),rfl⟩
    obtain ⟨v,hv⟩ := hm
    have hk : x ᵥ* (peel j T).map g = 0 := by
      funext b
      exact congrFun h (E.symm b)
    let N := (Separate.swapFirst (peel j T)).col (a,u)
    have hv' : (peel j T).map g *ᵥ (g ∘ v) = g ∘ N := by
      funext i
      rw [← RingHom.map_mulVec]
      exact congrArg g (congrFun hv i)
    change (g ∘ N) ⬝ᵥ x = 0
    rw [dotProduct_comm, ← hv', dotProduct_mulVec, hk, zero_dotProduct]
  rw [mulVec, dotProduct, ← Equiv.sum_comp E.symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u _
  have he (i : m) : tailPower J x (E.symm (i,u)) =
      x i * ∏ l : {l : J // l ≠ j}, x (u l) := by
    unfold tailPower
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
    congr 1
    · simp [E, Equiv.piSplitAt_symm_apply]
    apply Fintype.prod_congr
    intro l
    simp [E, Equiv.piSplitAt_symm_apply, l.property]
  simp only [Matrix.map_apply, he, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul]

theorem eval_form (g : K →+* F) (T : Matrix m (J → m) K) (v : m → K)
    (hf : HasForm T v) (x : m → F) :
    (x ᵥ* T.map g) ⬝ᵥ tailPower J x = ∑ i, g (v i) * x i ^ Fintype.card (Option J) := by
  unfold HasForm at hf
  have h := congrArg (eval₂Hom g x) hf
  simp only [map_sum, map_mul, map_prod, eval₂Hom_C, eval₂Hom_X', map_pow] at h
  rw [← h]
  simp only [vecMul_apply, dotProduct, Matrix.col_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option J => m)).symm
  rintro ⟨a,t⟩
  rw [Fintype.prod_option]
  change x a * g (T a t) * ∏ j, x (t j) = g (T a t) * (x a * ∏ j, x (t j))
  ring

variable [DecidableEq m]

theorem linear_diagonal (g : K →+* F)
    (U : (m → K) →ₗ[K] Matrix m (J → m) K) (B : Matrix m (J → m) K)
    (hf : ∀ y, HasForm (U y + B) y) (x : m → F) (i : m) :
    (x ᵥ* (U (Pi.single i 1)).map g) ⬝ᵥ tailPower J x =
      x i ^ Fintype.card (Option J) := by
  have he := eval_form g _ _ (hf (Pi.single i 1)) x
  have hz := eval_form g _ _ (hf 0) x
  simp only [map_zero, zero_add, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hz
  rw [Matrix.map_add g (map_add g), vecMul_add, add_dotProduct, hz, add_zero] at he
  rw [he, Fintype.sum_eq_single i]
  · simp
  · intro a ha
    simp [Pi.single_eq_of_ne ha]

theorem dual_range {n : Type} [Fintype n] (A : Matrix m n F)
    (f : (m → F) →ₗ[F] F) (h : A.mulVecLin.range ≤ f.ker) :
    (fun i => f (Pi.single i 1)) ᵥ* A = 0 := by
  rw [Matrix.range_mulVecLin] at h
  funext j
  have he := congrArg f ((Pi.basisFun F m).sum_repr (A.col j))
  simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at he
  rw [vecMul_apply, dotProduct_comm]
  exact he.trans (h (Submodule.subset_span ⟨j, rfl⟩))

variable [Nonempty J]

theorem project_pair (g : K →+* F)
    (U : (m → K) →ₗ[K] Matrix m (J → m) K) (B : Matrix m (J → m) K)
    (hf : ∀ y, HasForm (U y + B) y) (t : m → K) (hs : CommonSupport (U t + B))
    (C : Matrix (J → m) m K) (x : m → F) (hx : x ᵥ* (U t + B).map g = 0)
    (i : m) :
    (x ᵥ* (U (Pi.single i 1) * (1 - C * (U t + B))).map g) ⬝ᵥ tailPower J x =
      x i ^ Fintype.card (Option J) := by
  rw [Matrix.map_mul, Matrix.map_sub g (map_sub g), Matrix.map_one g (map_zero g) (map_one g),
    Matrix.map_mul, ← vecMul_vecMul, ← Matrix.dotProduct_mulVec, sub_mulVec,
    one_mulVec, ← mulVec_mulVec, tail_zero g _ hs x hx, mulVec_zero, sub_zero]
  exact linear_diagonal g U B hf x i

/-- Test both Frobenius-twisted column spaces with one functional. Raising
the equation to the d-th power avoids any perfection hypothesis on F. -/
theorem sharp_support {p e : ℕ} [ExpChar F p]
    (g : K →+* F) (hd : Fintype.card (Option J) = p ^ e)
    (U : (m → K) →ₗ[K] Matrix m (J → m) K) (B : Matrix m (J → m) K)
    (hf : ∀ y, HasForm (U y + B) y) (t : m → K) (hs : CommonSupport (U t + B))
    (C : Matrix (J → m) m K) (h : m → F) :
    h ∈ ((∑ i, h i • ((U (Pi.single i 1) * (1 - C * (U t + B))).map g)).map
      (iterateFrobenius F p e)).mulVecLin.range ⊔
      ((U t + B).map ((iterateFrobenius F p e).comp g)).mulVecLin.range := by
  by_contra hn
  obtain ⟨f, hf', hk⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨ha,hb⟩ := sup_le_iff.mp hk
  let x := fun i => f (Pi.single i 1)
  let φ := iterateFrobenius F p e
  let N := fun i => U (Pi.single i 1) * (1 - C * (U t + B))
  have hx : x ᵥ* (U t + B).map (φ.comp g) = 0 := dual_range _ f hb
  have hz : x ᵥ* (∑ i, h i • (N i).map g).map φ = 0 := dual_range _ f ha
  have hm : (∑ i, h i • (N i).map g).map φ =
      ∑ i, φ (h i) • (N i).map (φ.comp g) := by
    ext
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, RingHom.comp_apply]
  have he : ∑ i, h i * x i = f h := by
    simpa only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul, x]
      using congrArg f ((Pi.basisFun F m).sum_repr h)
  apply hf'
  apply eq_zero_of_pow_eq_zero (n := p ^ e)
  rw [← he, sum_pow_char_pow p e]
  calc
    _ = (x ᵥ* (∑ i, h i • (N i).map g).map φ) ⬝ᵥ tailPower J x := by
      rw [hm, vecMul_sum, sum_dotProduct]
      apply Fintype.sum_congr
      intro i
      rw [vecMul_smul, smul_dotProduct, smul_eq_mul, mul_pow]
      rw [show (x ᵥ* (N i).map (φ.comp g)) ⬝ᵥ tailPower J x = _ from
        project_pair (φ.comp g) U B hf t hs C x hx i, hd]
      rfl
    _ = 0 := by rw [hz, zero_dotProduct]

end TensorRigidity.Sharp
