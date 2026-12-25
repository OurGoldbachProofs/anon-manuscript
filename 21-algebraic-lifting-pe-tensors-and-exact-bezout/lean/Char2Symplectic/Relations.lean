import Char2Symplectic.EvenMaxRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace Char2Symplectic
open Matrix
variable {ι E F K : Type} [Fintype ι] [DecidableEq ι] [Field K] [AddCommGroup E] [Module K E]

/-- Extending a symmetric relation whose first projection is injective. -/
theorem symmetricExtension (Y X : E →ₗ[K] (ι → K)) (hy : Function.Injective Y)
    (hs : ∀ u v, Y u ⬝ᵥ X v = X u ⬝ᵥ Y v) :
    ∃ U : Matrix ι ι K, Uᵀ = U ∧ ∀ v, U *ᵥ Y v = X v := by
  obtain ⟨g,hg⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hy)
  have hl (v : E) : g (Y v) = v := DFunLike.congr_fun hg v
  let P := (Y.comp g).toMatrix'
  let T := (X.comp g).toMatrix'
  have hp (x) : P *ᵥ x = Y (g x) := by rw [← toLin'_apply,toLin'_toMatrix']; rfl
  have ht (x) : T *ᵥ x = X (g x) := by rw [← toLin'_apply,toLin'_toMatrix']; rfl
  have e (v) : Pᵀ *ᵥ X v = Tᵀ *ᵥ Y v := by
    funext i
    have h := hs (g (Pi.single i 1)) v
    rw [← hp,← ht,dotProduct_comm (P *ᵥ _), dotProduct_comm (T *ᵥ _),
      dotProduct_mulVec,dotProduct_mulVec,dotProduct_single_one,dotProduct_single_one] at h
    rw [mulVec_transpose,mulVec_transpose]; exact h
  have hsym : Pᵀ * T = Tᵀ * P := by
    apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,← mulVec_mulVec,hp,ht,e]
  refine ⟨T + Tᵀ - Pᵀ * T, ?_, fun v => ?_⟩
  · rw [transpose_sub,transpose_add,transpose_transpose,transpose_mul,transpose_transpose,
      hsym,add_comm]
  · rw [sub_mulVec,add_mulVec,← mulVec_mulVec,ht,hl,e,add_sub_cancel_right]

theorem detKernel (M : Matrix ι ι K) :
    M.det ≠ 0 ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  exact LinearMap.ker_eq_bot.symm.trans (LinearMap.ker_eq_bot' (f := M.mulVecLin))

def pad (B : Matrix ι ι K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K := fromBlocks 0 0 0 B

theorem rankPad (B : Matrix ι ι K) : (pad B).rank ≤ Fintype.card ι := by
  have he : pad B = fromRows 0 B * fromCols 0 (1 : Matrix ι ι K) := by
    rw [fromRows_mul_fromCols]; simp [pad]
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

variable [CharP K 2] [Field F] [Fintype F]

omit [DecidableEq ι] [CharP K 2] in
theorem symPair {M : Matrix ι ι K} (h : Mᵀ = M) (u v : ι → K) :
    u ⬝ᵥ M *ᵥ v = M *ᵥ u ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,h]

omit [DecidableEq ι] [CharP K 2] [Fintype ι] in
theorem bendSym {B : Matrix ι ι K} (hb : Bᵀ = B) (d : ι → K) (q : ℕ) (t : K) :
    (bend q B d t)ᵀ = bend q B d t := by
  rw [bend,transpose_add,transpose_smul,transpose_smul,hb]
  congr 2
  ext i j; exact mul_comm _ _

/-- Includes arbitrary vertical vectors in the relation (X,Z). -/
theorem relationDescent (f : F →+* K) (X Z : E →ₗ[K] (ι → K))
    (hs : ∀ u v, X u ⬝ᵥ Z v = Z u ⬝ᵥ X v)
    (B : Matrix ι ι K) (hb : Bᵀ = B) (d : ι → K) (hd : ∀ i, d i ^ 2 = B i i)
    (hr : Fintype.card ι ≤ Fintype.card F) (t : K)
    (ht : ∀ v, Z v + bend (Fintype.card F) B d t *ᵥ X v = 0 → v = 0) :
    ∃ a : F, ∀ v, Z v + (f a • B) *ᵥ X v = 0 → v = 0 := by
  let S := bend (Fintype.card F) B d t
  let Y := Z + S.mulVecLin.comp X
  have hY (v) : Y v = Z v + S *ᵥ X v := rfl
  have hy : Function.Injective Y := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ht)
  have hS : Sᵀ = S := bendSym hb _ _ _
  obtain ⟨U,hu,he⟩ := symmetricExtension Y X hy (by
    intro v w
    rw [hY,hY,add_dotProduct,dotProduct_add,hs,symPair hS])
  let A := fromBlocks U 1 1 S
  let D := Sum.elim (0 : ι → K) d
  have ha : Aᵀ = A := by rw [show A = _ from rfl,fromBlocks_transpose,hu,hS,transpose_one]
  have hp : (pad B)ᵀ = pad B := by rw [pad,fromBlocks_transpose,hb,transpose_zero]
  have hd' (i) : D i ^ 2 = pad B i i := by cases i <;> simp [D,pad,hd]
  have hmat : A + bend (Fintype.card F) (pad B) D t = fromBlocks U 1 1 0 := by
    ext i j
    cases i <;> cases j <;> simp [A,S,pad,bend,D,vecMulVec,CharTwo.add_self_eq_zero]
  have ht' : (A + bend (Fintype.card F) (pad B) D t).det ≠ 0 := by
    rw [hmat,detKernel]
    intro x hx
    rw [fromBlocks_mulVec,one_mulVec,one_mulVec,zero_mulVec,add_zero] at hx
    have h1 : x ∘ Sum.inl = 0 := funext fun i => congrFun hx (Sum.inr i)
    have h2 : U *ᵥ (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := funext fun i => congrFun hx (Sum.inl i)
    rw [h1,mulVec_zero,zero_add] at h2
    funext i
    cases i with
    | inl i => exact congrFun h1 i
    | inr i => exact congrFun h2 i
  obtain ⟨a,h⟩ := descendDet f A (pad B) D ha hp hd' ((rankPad B).trans hr) t ht'
  have heq : A + f a • pad B = fromBlocks U 1 1 (S + f a • B) := by
    ext i j; cases i <;> cases j <;> simp [A,pad]
  rw [heq,detKernel] at h
  refine ⟨a, fun v hv => hy ?_⟩
  have hh := h (Sum.elim (Y v) (X v)) (by
    rw [fromBlocks_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr,one_mulVec,one_mulVec,
      he,add_mulVec,hY]
    ext i
    cases i with
    | inl i => exact CharTwo.add_self_eq_zero _
    | inr i =>
      have hv' := congrFun hv i
      simp only [Sum.elim_inr,Pi.add_apply,Pi.zero_apply] at hv' ⊢
      grind)
  rw [map_zero]
  exact funext fun i => congrFun hh (Sum.inl i)

end Char2Symplectic
