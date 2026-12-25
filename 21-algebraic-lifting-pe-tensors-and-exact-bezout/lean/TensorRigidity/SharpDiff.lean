import TensorRigidity.SeparateFactorBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Sharp

open Matrix Module

variable {F ι τ : Type*} [Field F]

/-- An entrywise endomorphism cannot increase rank, by an ordinary
rank factorization over the original field. -/
theorem entry_rank [Fintype ι] [Fintype τ] (A : Matrix ι τ F) (φ : F →+* F) :
    (A.map φ).rank ≤ A.rank := by
  obtain ⟨Y,D,_,_,_,_,h,_,_⟩ := Separate.factor_columns A rfl
    (Module.finBasis F (LinearMap.range A.mulVecLin))
  calc (A.map φ).rank
    _ = ((Y.map φ) * (D.map φ)).rank :=
      congrArg Matrix.rank ((congrArg (fun M : Matrix ι τ F => M.map φ) h).trans Matrix.map_mul)
    _ ≤ (Y.map φ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ A.rank := by simpa using (Y.map φ).rank_le_card_width

/-- A linear map with image containing as many directions as the allowed
part of the domain has zero kernel there. No normalization is needed. -/
theorem restricted_nullity {V Z : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F V]
    (A : V →ₗ[F] Z) (Y W L : Submodule F V) (ht : Disjoint L W)
    (hr : finrank F Y ≤ finrank F (LinearMap.range (A.domRestrict ((Y ⊔ W) ⊓ L))))
    (h : V) (hy : h ∈ Y ⊔ W) (hl : h ∈ L) (ha : A h = 0) : h = 0 := by
  let U := (Y ⊔ W) ⊓ L
  have h₁ : U ⊔ W ≤ Y ⊔ W := sup_le inf_le_left le_sup_right
  have h₂ : U ⊓ W = ⊥ := (Disjoint.mono_left inf_le_right ht).eq_bot
  have h₃ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq Y W
  rw [h₂, finrank_bot, add_zero] at h₄
  have hu : finrank F U ≤ finrank F Y := by omega
  have hle := (A.domRestrict U).finrank_range_add_finrank_ker
  have hk : LinearMap.ker (A.domRestrict U) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have he : finrank F U ≤ finrank F (A.domRestrict U).range := hu.trans hr
    omega
  have hh : (⟨h,hy,hl⟩ : U) = 0 :=
    LinearMap.ker_eq_bot'.mp hk _ ha
  exact congrArg Subtype.val hh

variable {K : Type*} [Field K] [Algebra K F]

theorem differentiate_mv [Fintype τ] (D : Derivation K F F)
    (M : Matrix ι τ F) (x : τ → F) :
    D ∘ (M *ᵥ x) = M *ᵥ (D ∘ x) + M.map D *ᵥ x := by
  funext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, D.leibniz,
    smul_eq_mul, Finset.sum_add_distrib, Pi.add_apply, Matrix.map_apply]
  simp only [mul_comm]

theorem const_mv [Fintype τ] (D : Derivation K F F)
    (M : Matrix ι τ F) (hm : M.map D = 0) (x : τ → F) :
    D ∘ (M *ᵥ x) = M *ᵥ (D ∘ x) := by
  rw [differentiate_mv, hm, Matrix.zero_mulVec, add_zero]

theorem frob_constants {p e : ℕ} [ExpChar F p] (hp : p.Prime) (he : 0 < e)
    (D : Derivation K F F) (M : Matrix ι τ F) :
    (M.map (iterateFrobenius F p e)).map D = 0 := by
  have : CharP F p := (expChar_prime_iff F hp).mp inferInstance
  ext i j
  simp only [Matrix.map_apply, iterateFrobenius_def, D.leibniz_pow, nsmul_eq_mul,
    Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow he.ne', zero_mul, Matrix.zero_apply]

theorem algebra_constants (D : Derivation K F F) (M : Matrix ι τ K) :
    (M.map (algebraMap K F)).map D = 0 := by
  ext i j
  exact D.map_algebraMap _

theorem derivative_support {σ : Type*} [Fintype τ] [Fintype σ]
    (D : Derivation K F F) (M : Matrix ι τ F) (N : Matrix ι σ F)
    (hm : M.map D = 0) (hn : N.map D = 0) (x : ι → F)
    (hx : x ∈ M.mulVecLin.range ⊔ N.mulVecLin.range) :
    D ∘ x ∈ M.mulVecLin.range ⊔ N.mulVecLin.range := by
  obtain ⟨_, ⟨a,rfl⟩, _, ⟨b,rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  refine Submodule.mem_sup.mpr ⟨_, ⟨D ∘ a,rfl⟩, _, ⟨D ∘ b,rfl⟩, ?_⟩
  simp only [Matrix.mulVecLin_apply, ← const_mv D M hm, ← const_mv D N hn]
  funext i
  simp only [Pi.add_apply, Function.comp_apply, map_add]

theorem derivative_linear [Fintype ι] (D : Derivation K F F) (R : ι → Matrix ι τ K)
    (x : ι → F) :
    (∑ i, x i • ((R i).map (algebraMap K F))).map D =
    ∑ i, D (x i) • ((R i).map (algebraMap K F)) := by
  ext j k
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, D.leibniz, D.map_algebraMap, mul_zero, zero_add, mul_comm]

theorem complement_disjoint {σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (P : Matrix σ ι K) (Y : Matrix ι σ K) (hi : P * Y = 1) :
    Disjoint (P.map (algebraMap K F)).mulVecLin.ker
      (Y.map (algebraMap K F)).mulVecLin.range := by
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨v,rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, ← Matrix.map_mul, hi,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at hx
  rw [hx,map_zero]

variable {m n s : Type*} [Fintype m] [Fintype n]

/-- Multiplying the pencil by the fixed column c gives a linear map. -/
def columnMap (R : m → Matrix m n K) (c : n → F) : (m → F) →ₗ[F] m → F where
  toFun x := (∑ i, x i • ((R i).map (algebraMap K F))) *ᵥ c
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.add_mulVec]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
      ← Finset.smul_sum, Matrix.smul_mulVec]

theorem derivative_column [DecidableEq n] (D : Derivation K F F)
    (R : m → Matrix m n K) (c : n → F) (j : n)
    (hc : ∀ k, D (c k) = if j = k then 1 else 0)
    (h : m → F) (hk : (∑ i, h i • ((R i).map (algebraMap K F))) *ᵥ c = 0) :
    columnMap R c (D ∘ h) = -(∑ i, h i • ((R i).map (algebraMap K F))).col j := by
  have he := differentiate_mv D (∑ i, h i • ((R i).map (algebraMap K F))) c
  have hdc : D ∘ c = Pi.single j 1 := by
    funext k
    simp only [Function.comp_apply, hc, Pi.single_apply, eq_comm]
  have h0 : D ∘ (0 : m → F) = 0 := by funext i; simp
  rw [hk, h0, hdc, Matrix.mulVec_single_one, derivative_linear] at he
  exact eq_neg_of_add_eq_zero_right he.symm

/-- A rational-function column with independent derivatives eliminates every
nonzero kernel vector satisfying the Frobenius support constraint. -/
theorem sharp_diff [Fintype s] [DecidableEq n] [DecidableEq s] {p e : ℕ} [ExpChar F p]
    (hp : p.Prime) (he : 0 < e) (D : n → Derivation K F F) (c : n → F)
    (hc : ∀ j k, D j (c k) = if j = k then 1 else 0)
    (R : m → Matrix m n K) (P : Matrix s m K) (Y : Matrix m s K)
    (hi : P * Y = 1) (h : m → F)
    (hs : h ∈ ((∑ i, h i • ((R i).map (algebraMap K F))).map
      (iterateFrobenius F p e)).mulVecLin.range ⊔ (Y.map (algebraMap K F)).mulVecLin.range)
    (hk : (∑ i, h i • ((R i).map (algebraMap K F))) *ᵥ c = 0)
    (hk' : P.map (algebraMap K F) *ᵥ h = 0) : h = 0 := by
  let M := ∑ i, h i • ((R i).map (algebraMap K F))
  let T := M.map (iterateFrobenius F p e)
  let Q := P.map (algebraMap K F)
  let Z := Y.map (algebraMap K F)
  let U := (T.mulVecLin.range ⊔ Z.mulVecLin.range) ⊓ Q.mulVecLin.ker
  have hu (j : n) : D j ∘ h ∈ U := by
    refine ⟨derivative_support (D j) T Z (frob_constants hp he (D j) M)
      (algebra_constants (D j) Y) h hs, ?_⟩
    change Q *ᵥ (D j ∘ h) = 0
    change Q *ᵥ h = 0 at hk'
    rw [← const_mv (D j) Q (algebra_constants (D j) P), hk']
    funext i
    simp
  have hle : M.mulVecLin.range ≤ ((columnMap R c).domRestrict U).range := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    apply (Submodule.neg_mem_iff _).mp
    exact ⟨⟨_,hu j⟩, derivative_column (D j) R c j (hc j) h hk⟩
  have hr := (entry_rank M (iterateFrobenius F p e)).trans (Submodule.finrank_mono hle)
  exact restricted_nullity (columnMap R c) T.mulVecLin.range Z.mulVecLin.range
    Q.mulVecLin.ker (complement_disjoint P Y hi) hr h hs hk' hk

end TensorRigidity.Sharp
