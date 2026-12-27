import QuadraticFormsAndSpinorGenera.Pfister
import QuadraticFormsAndSpinorGenera.Cassels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Pfister

noncomputable section

universe u v
variable {K : Type u} [Field K]

open Cassels Matrix Module

variable {ι κ : Type} [Fintype ι] [Fintype κ] {E : Type*} [Field E]

omit [Fintype κ] in
theorem gram_entry [DecidableEq ι] (a : ι → K) (M : Matrix ι κ K) (i j : κ) :
    (M.transpose * diagonal a * M) i j = pair a (M.col i) (M.col j) := by
  rw [Matrix.mul_apply]
  unfold pair
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm (M t i)]
  rfl

theorem gram_zero [DecidableEq ι] (a : ι → K) (M : Matrix ι κ K)
    (h : ∀ i j, pair a (M.col i) (M.col j) = 0) (v : κ → K) :
    diag a (M.mulVec v) = 0 := by
  have hz : M.transpose * diagonal a * M = 0 := by
    ext i j
    rw [gram_entry, h, Matrix.zero_apply]
  have hv := congrArg (fun D : Matrix κ κ K => v ⬝ᵥ D.mulVec v) hz
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.zero_mulVec,
    dotProduct_zero] at hv
  rw [← hv]
  unfold Cassels.diag dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.vecMul_diagonal]
  ring

theorem extend_injective (e : K →+* E) (M : Matrix ι κ K) (L : Matrix κ ι K)
    [DecidableEq κ] (h : L * M = 1) : Function.Injective (M.map e).mulVecLin := by
  have hl : L.map e * M.map e = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one e (map_zero e) (map_one e)]
  have inv : Function.LeftInverse (L.map e).mulVec (M.map e).mulVecLin := by
    intro x
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hl, Matrix.one_mulVec]
  exact inv.injective

theorem extend_isotropic [NeZero (2 : K)] (e : K →+* E)
    (a : ι → K) (M : Matrix ι κ K)
    (hm : ∀ v, diag a (M.mulVec v) = 0) (v : κ → E) :
    diag (e ∘ a) ((M.map e).mulVec v) = 0 := by
  classical
  apply gram_zero
  intro i j
  have hi (t : κ) : diag a (M.col t) = 0 := by
    simpa only [Matrix.mulVec_single_one] using hm (Pi.single t 1)
  have hij := hm (Pi.single i 1 + Pi.single j 1)
  rw [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hij
  have hx := expand a (M.col i) (M.col j) 1 1
  simp only [one_mul, ← Pi.add_def, hij, hi, mul_zero, zero_add, add_zero, mul_one] at hx
  have hz := (mul_eq_zero.mp hx.symm).resolve_left (NeZero.ne (2 : K))
  exact (map_pair e a (M.col i) (M.col j)).symm.trans (by rw [hz, map_zero])

/-- A Gram-zero frame extends by applying the field map to the frame
matrix and to its left inverse. -/
theorem hyperbolic_map [NeZero (2 : K)] (e : K →+* E) (a : ι → K)
    (h : Hyperbolic (diag a)) : Hyperbolic (diag (e ∘ a)) := by
  classical
  obtain ⟨S,hd,hs⟩ := h
  let T := (finBasis K S).equivFun.symm
  let f := S.subtype.comp T.toLinearMap
  have inj : Function.Injective f := S.injective_subtype.comp T.injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let M := LinearMap.toMatrix' f
  let L := LinearMap.toMatrix' g
  have hl : L * M = 1 := by
    unfold L M
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  refine ⟨(M.map e).mulVecLin.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (extend_injective e M L hl),
      finrank_pi, finrank_pi, Fintype.card_fin]
    rwa [finrank_pi] at hd
  · rintro _ ⟨v,rfl⟩
    apply extend_isotropic e a M _ v
    intro w
    unfold M
    rw [LinearMap.toMatrix'_mulVec]
    exact hs _ (T w).property

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem transport {q : V → K} {r : W → K} (T : V ≃ₗ[K] W) (h : Hyperbolic q)
    (hz : ∀ x, q x = 0 → r (T x) = 0) : Hyperbolic r := by
  obtain ⟨S,hd,hs⟩ := h
  refine ⟨S.map T.toLinearMap, ?_, ?_⟩
  · rwa [T.finrank_map_eq, ← T.finrank_eq]
  · rintro _ ⟨x,hx,rfl⟩
    exact hz _ (hs x hx)

theorem orthogonal [FiniteDimensional K V] [FiniteDimensional K W]
    {q : V → K} {r : W → K} (h : Hyperbolic q) (k : Hyperbolic r) :
    Hyperbolic (fun z : V × W => q z.1 + r z.2) := by
  obtain ⟨S,hd,hs⟩ := h
  obtain ⟨T,he,ht⟩ := k
  let f := S.subtype.prodMap T.subtype
  have inj : Function.Injective f := S.injective_subtype.prodMap T.injective_subtype
  refine ⟨f.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, finrank_prod, finrank_prod]
    omega
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    exact (congrArg₂ (· + ·) (hs x x.property) (ht y y.property)).trans (zero_add _)

theorem pair_split [NeZero (2 : K)] (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    SplitHyperbolic (fun z : (ι → K) × (ι → K) => diag a z.1 - diag a z.2) :=
  split_difference a ha

theorem hyperbolic_anisotropic (a : ι → K) (h : Hyperbolic (diag a)) (ha : Anis a) :
    Fintype.card ι = 0 := by
  obtain ⟨S,hd,hs⟩ := h
  have hb : S = ⊥ := eq_bot_iff.mpr fun x hx => ha x (hs x hx)
  rw [hb, finrank_bot, finrank_pi] at hd
  omega

theorem coeff_map {n : ℕ} (e : K →+* E) (c : Fin n → Kˣ) :
    coeff (fun i => Units.map e.toMonoidHom (c i)) = e ∘ coeff c := by
  induction n with
  | zero =>
    funext i
    change (1 : E) = e 1
    exact (map_one e).symm
  | succ n ih =>
    funext i
    change Index n ⊕ Index n at i
    cases i with
    | inl j => exact congrFun (ih fun i => c i.succ) j
    | inr j =>
      have hh := congrFun (ih fun i => c i.succ) j
      change ((-Units.map e.toMonoidHom (c 0) *
        weight (fun i : Fin n => Units.map e.toMonoidHom (c i.succ)) j : Eˣ) : E) =
        e ((-c 0 * weight (fun i : Fin n => c i.succ) j : Kˣ) : K)
      rw [Units.val_mul, Units.val_neg, Units.val_mul, Units.val_neg,
        map_mul, map_neg, Units.coe_map]
      exact congrArg (fun z => -e (c 0) * z) hh

theorem coeff_apply {n : ℕ} (c : Fin n → Kˣ) : ⇑(form c) = diag (coeff c) :=
  funext <| form_apply c

end
end Pfister
end QuadraticFormsAndSpinorGenera
