import TensorRigidity.MinorCard

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Sharp

open Matrix Finset

open TensorRigidity.Minor
open scoped Pointwise
variable {K F E ι σ : Type*} [Field K] [Field F]

theorem power_product {α : Type*} (U : Submodule F (E → F)) (f : α → E → F)
    (h : ∀ i, f i ∈ U) (S : Finset α) : (∏ i ∈ S, f i) ∈ U ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, pow_zero, ← Submodule.one_le]
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx, prod_insert hx, pow_succ']
    exact Submodule.mul_mem_mul (h x) ih

/-- Extend scalars and clear the same denominator once per coordinate. -/
theorem scale_stage (e : K →+* F) (y : ι → E → K) (D : E → F)
    (U : Submodule F (E → F)) (hD : D ∈ U) (hy : ∀ i, D * (e ∘ y i) ∈ U)
    (L : ℕ) (g : E → K) (hg : g ∈ stage y ^ L) :
    D ^ L * (e ∘ g) ∈ U ^ L := by
  rw [stage, Submodule.span_pow] at hg
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨v, hv, rfl⟩ := Set.mem_pow_iff_prod.mp h
    have ht (j : Fin L) : D * (e ∘ v j) ∈ U := by
      obtain ⟨i, hi⟩ := hv j
      rw [← hi]
      cases i with
      | none =>
        have h1 : e ∘ (1 : E → K) = 1 := by ext; simp
        change D * (e ∘ (1 : E → K)) ∈ U
        rw [h1, mul_one]
        exact hD
      | some i => exact hy i
    have hp := power_product U _ ht univ
    rw [card_univ, Fintype.card_fin, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hp
    have he : e ∘ (∏ i, v i) = ∏ i, e ∘ v i := by ext; simp [Finset.prod_apply]
    rw [he]
    exact hp
  | zero =>
    have h0 : e ∘ (0 : E → K) = 0 := by ext; simp
    rw [h0, mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have he : e ∘ (x + y) = e ∘ x + e ∘ y := by ext; simp
    rw [he, mul_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have he : e ∘ (a • x) = e a • (e ∘ x) := by ext; simp
    rw [he, mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

theorem scaled_full [Fintype E] (e : K →+* F) (y : ι → E → K) (D : E → F)
    (U : Submodule F (E → F)) (hD : D ∈ U) (h0 : ∀ t, D t ≠ 0)
    (hy : ∀ i, D * (e ∘ y i) ∈ U) (L : ℕ) (h : stage y ^ L = ⊤) : U ^ L = ⊤ := by
  classical
  rw [eq_top_iff, ← (Pi.basisFun F E).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  have ht : Pi.basisFun K E t ∈ stage y ^ L := by rw [h]; exact Submodule.mem_top
  have hm := scale_stage e y D U hD hy L _ ht
  have he : (D t ^ L)⁻¹ • (D ^ L * (e ∘ Pi.basisFun K E t)) = Pi.basisFun F E t := by
    funext r
    by_cases hr : r = t
    · simp [hr, Pi.basisFun_apply, pow_ne_zero L (h0 t)]
    · simp [Pi.basisFun_apply, hr]
  rw [← he]
  exact Submodule.smul_mem _ _ hm

theorem card_full [Fintype E] [Fintype σ] (z : σ → E → F) (l : ℕ)
    (h : stage z ^ l = ⊤) : Fintype.card E ≤ (Fintype.card σ + l).choose (Fintype.card σ) := by
  classical
  have he := stage_monomials z l
  rw [h, top_le_iff] at he
  have hr := finrank_le_of_span_eq_top he
  rw [Module.finrank_pi, Sym.card_sym_eq_choose, Fintype.card_option] at hr
  rw [show Fintype.card σ + 1 + l - 1 = Fintype.card σ + l by omega] at hr
  rw [Nat.choose_symm_add]
  exact hr

variable [Fintype ι] [DecidableEq ι]

theorem det_stage (z : σ → E → F) (A : E → Matrix ι ι F)
    (hA : ∀ i j, (fun t => A t i j) ∈ stage z) :
    (fun t => (A t).det) ∈ stage z ^ Fintype.card ι := by
  let M := Matrix.of fun (i j : ι) (t : E) => A t i j
  have he : (fun t => (A t).det) = M.det := by
    funext t
    exact (RingHom.map_det (Pi.evalRingHom (fun _ : E => F) t) M).symm
  rw [he, Matrix.det_apply']
  apply Submodule.sum_mem
  intro π _
  have hp := power_product (stage z) (fun i => M (π i) i) (fun i => hA (π i) i) univ
  rw [card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · simpa only [h, Units.val_one, Int.cast_one, one_mul] using hp
  · simpa [h] using (stage z ^ Fintype.card ι).neg_mem hp

theorem cramer_stage (z : σ → E → F) (A : E → Matrix ι ι F) (b : E → ι → F)
    (x : E → ι → F) (hA : ∀ i j, (fun t => A t i j) ∈ stage z)
    (hb : ∀ i, (fun t => b t i) ∈ stage z) (he : ∀ t, A t *ᵥ x t = b t) (i : ι) :
    (fun t => (A t).det * x t i) ∈ stage z ^ Fintype.card ι := by
  have hm : (fun t => (A t).det * x t i) = fun t => ((A t).updateCol i (b t)).det := by
    funext t
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, ← he,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [hm]
  apply det_stage z (fun t => (A t).updateCol i (b t))
  intro a c
  by_cases hc : c = i
  · subst c
    simpa only [Matrix.updateCol_self] using hb a
  · simpa only [Matrix.updateCol_ne hc] using hA a c

/-- A square system with entries in the affine span and a pointwise
nonzero determinant transfers interpolation over an arbitrary field extension. -/
theorem cramer_count [Fintype E] [Fintype σ] (g : K →+* F) (y : ι → E → K)
    (z : σ → E → F) (L : ℕ) (hy : Minor.stage y ^ L = ⊤)
    (A : E → Matrix ι ι F) (b : E → ι → F)
    (hA : ∀ i j, (fun t => A t i j) ∈ Minor.stage z)
    (hb : ∀ i, (fun t => b t i) ∈ Minor.stage z)
    (hd : ∀ t, (A t).det ≠ 0) (he : ∀ t, A t *ᵥ (fun i => g (y i t)) = b t) :
    Fintype.card E ≤ (Fintype.card σ + Fintype.card ι * L).choose (Fintype.card σ) := by
  apply card_full z
  rw [pow_mul]
  exact scaled_full g y _ _ (det_stage z A hA) hd
    (cramer_stage z A b (fun t i => g (y i t)) hA hb he) L hy

end TensorRigidity.Sharp
