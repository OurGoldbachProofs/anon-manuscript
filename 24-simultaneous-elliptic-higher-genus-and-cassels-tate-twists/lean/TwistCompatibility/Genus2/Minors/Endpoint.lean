import TwistCompatibility.Genus2.Minors.Generic

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix
variable {ι K : Type} [Field K] [CharP K 2] {r : ℕ}

omit [CharP K 2] in
theorem form_square (hr : r = 1 ∨ r = 2) (u : Fin r → K) :
    form K r *ᵥ (form K r *ᵥ u) = u := by
  rcases hr with rfl|rfl <;> ext i <;> fin_cases i <;>
    simp [mulVec, dotProduct, form, Fin.sum_univ_two]

theorem parallel (hr : r = 1 ∨ r = 2) (u v : Fin r → K) (k : Fin r)
    (hk : v k ≠ 0) (h : (form K r *ᵥ v) ⬝ᵥ u = 0) :
    u = (u k / v k) • v := by
  ext j
  have h' : u j * v k = u k * v j := by
    rcases hr with rfl|rfl
    · fin_cases j; fin_cases k; rfl
    · simp [mulVec, dotProduct, form, Fin.sum_univ_two] at h
      fin_cases j <;> fin_cases k <;> simp <;> grind
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  exact h'

variable [Fintype ι]

omit [CharP K 2] in
theorem borderSolution (A : Matrix ι ι K) (P : Matrix (Fin r) ι K)
    (x : ι → K) (y : Fin r → K) :
    (fromBlocks A Pᵀ P 0) *ᵥ (Sum.elim x y) = 0 ↔
      A *ᵥ x + Pᵀ *ᵥ y = 0 ∧ P *ᵥ x = 0 := by
  rw [fromBlocks_mulVec, zero_mulVec, add_zero]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨h₁,h₂⟩
    change Sum.elim (A *ᵥ x + Pᵀ *ᵥ y) (P *ᵥ x) = 0
    rw [h₁,h₂]
    ext (i|i) <;> rfl

omit [CharP K 2] in
theorem inject_nullity {τ : Type} [Fintype τ] (A : Matrix ι ι K) (B : Matrix τ τ K)
    (f : (ι → K) →ₗ[K] (τ → K)) (hf : Function.Injective f)
    (h : ∀ x, A *ᵥ x = 0 → B *ᵥ (f x) = 0) :
    nullity A ≤ nullity B := by
  let g := LinearMap.codRestrict (LinearMap.ker B.mulVecLin)
    (f.comp (LinearMap.ker A.mulVecLin).subtype) (fun x => h x.val x.property)
  exact LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective g from fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he)))

/-- For an endpoint at infinity a new block of unknowns is retained. If the
finite slope one meets the projection nontrivially, orthogonality forces the
projection at slope zero onto the same line. -/
theorem vertical (hr : r = 1 ∨ r = 2) (A : Matrix ι ι K) (ha : Aᵀ = A)
    (P : Matrix (Fin r) ι K) :
    ∃ b : K, (b = 0 ∨ b = 1) ∧
      nullity (A + b • pull P) ≤ nullity (fromBlocks A Pᵀ P 0) := by
  by_cases h : ∃ y, (A + pull P) *ᵥ y = 0 ∧ P *ᵥ y ≠ 0
  · obtain ⟨y,hy,hv⟩ := h
    let v := P *ᵥ y
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
    change v k ≠ 0 at hk
    rw [add_mulVec, pull, ← mulVec_mulVec, ← mulVec_mulVec] at hy
    let c : (ι → K) →ₗ[K] K :=
      { toFun := fun x => (P *ᵥ x) k / v k
        map_add' := by intro x z; rw [mulVec_add, Pi.add_apply, add_div]
        map_smul' := by intro a x; simp [mulVec_smul, mul_div_assoc] }
    let f : (ι → K) →ₗ[K] (ι ⊕ Fin r → K) :=
      { toFun := fun x => Sum.elim (x + c x • y) (c x • (form K r *ᵥ v))
        map_add' := by
          intro x z
          ext (i|i) <;> simp [add_smul]
          ring
        map_smul' := by
          intro a x
          ext (i|i) <;> simp [mul_smul]
          ring }
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hz : c x • (form K r *ᵥ v) = 0 :=
        funext fun j => congrFun hx (Sum.inr j)
      have he : c x = 0 := by
        rcases smul_eq_zero.mp hz with h₁|h₁
        · exact h₁
        · exact (hv (by change v = 0; rw [← form_square hr v, h₁, mulVec_zero])).elim
      have he' : x + c x • y = 0 := funext fun j => congrFun hx (Sum.inl j)
      simpa [he] using he'
    refine ⟨0, Or.inl rfl, ?_⟩
    rw [zero_smul, add_zero]
    refine inject_nullity _ _ f hf fun x hx => ?_
    have ho : (form K r *ᵥ v) ⬝ᵥ (P *ᵥ x) = 0 := by
      rw [← dotProduct_transpose_mulVec]
      have h' : Pᵀ *ᵥ (form K r *ᵥ v) = A *ᵥ y :=
        (eq_neg_of_add_eq_zero_right hy).trans (by ext i; exact CharTwo.neg_eq _)
      rw [h', Matrix.IsSymm.dotProduct_mulVec_comm ha, hx, dotProduct_zero]
    have he : P *ᵥ x = c x • v := parallel hr _ v k hk ho
    apply (borderSolution A P (x + c x • y) (c x • (form K r *ᵥ v))).mpr
    constructor
    · rw [mulVec_add, hx, zero_add, mulVec_smul, mulVec_smul, ← smul_add,
        show A *ᵥ y + Pᵀ *ᵥ (form K r *ᵥ v) = 0 from hy, smul_zero]
    · rw [mulVec_add, he, mulVec_smul]
      ext i
      exact CharTwo.add_self_eq_zero _
  · push Not at h
    refine ⟨1, Or.inr rfl, ?_⟩
    rw [one_smul]
    let f : (ι → K) →ₗ[K] (ι ⊕ Fin r → K) :=
      { toFun := fun x => Sum.elim x 0
        map_add' := by intro x z; ext (i|i) <;> simp
        map_smul' := by intro a x; ext (i|i) <;> simp }
    have hf : Function.Injective f := fun _ _ e => funext fun j => congrFun e (Sum.inl j)
    refine inject_nullity _ _ f hf fun x hx => ?_
    have he := h x hx
    rw [add_mulVec, pull, ← mulVec_mulVec, he, mulVec_zero, add_zero] at hx
    exact (borderSolution A P x 0).mpr ⟨by rw [hx,mulVec_zero,add_zero],he⟩

end TwistCompatibility.Genus2.Minors
