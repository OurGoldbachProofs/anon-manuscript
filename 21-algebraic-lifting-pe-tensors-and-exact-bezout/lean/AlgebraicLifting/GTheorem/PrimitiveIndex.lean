import AlgebraicLifting.GTheorem.Inertia

/-! Recover the primitive sign from the full negative index and its restriction to support multiples. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.GTheorem.McMullen
open Module Finset Filter Topology Function QuadraticMap
open scoped Classical Pointwise

variable {m n : ℕ} {B : Form n} {W : Submodule ℝ (E n)} {x : E n}

def diagonal (B : Form n) : SquareForm n := LinearMap.BilinMap.toQuadraticMap B
def NegativeSpace (B : Form n) (W : Submodule ℝ (E n)) :=
  ∀ y ∈ W, y ≠ 0 → B y y < 0

theorem negative_disjoint (hw : NegativeSpace B W) : Disjoint W (B.orthogonal W) := by
  apply Submodule.disjoint_def.mpr
  intro y hy hy'
  by_contra hh
  exact (hw y hy hh).ne (hy' y hy)

theorem maximal_nonnegative (hs : B.IsSymm) (hw : NegativeSpace B W)
    (hm : finrank ℝ W = sigNeg (diagonal B)) (hx : x ∈ B.orthogonal W) : 0 ≤ B x x := by
  by_contra! hn
  have hne : x ≠ 0 := fun h => by rw [h,map_zero] at hn; exact lt_irrefl _ hn
  have h₁ : W < W ⊔ Submodule.span ℝ {x} := by
    refine lt_of_le_of_ne le_sup_left fun h => hne ?_
    have hx' : x ∈ W := by
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    exact Submodule.disjoint_def.mp (negative_disjoint hw) x hx' hx
  apply (Submodule.finrank_lt_finrank_of_lt h₁).not_ge
  rw [hm]
  apply le_sigNeg_of_negDef
  intro y hy
  change 0 < - B y.val y.val
  rw [neg_pos]
  obtain ⟨z,hz,w,hw',he⟩ := Submodule.mem_sup.mp y.property
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw'
  have hz₁ := hx z hz
  have hz₂ : B x z = 0 := hs.isRefl.eq_zero hz₁
  rw [← he]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hz₁,hz₂,mul_zero,add_zero,zero_add]
  by_cases h : a = 0
  · subst a
    rw [zero_smul,add_zero] at he
    rw [zero_mul,add_zero]
    exact hw z hz fun h => hy (Subtype.ext (he.symm.trans h))
  have hz₀ : B z z ≤ 0 := by
    by_cases hz' : z = 0
    · rw [hz',map_zero]
    exact (hw z hz hz').le
  rw [← mul_assoc]
  exact add_neg_of_nonpos_of_neg hz₀ (mul_neg_of_pos_of_neg (mul_self_pos.mpr h) hn)

theorem maximal_strict (hs : B.IsSymm) (hw : NegativeSpace B W)
    (hm : finrank ℝ W = sigNeg (diagonal B)) (hx : x ∈ B.orthogonal W)
    (hn : ¬ ∀ y, B x y = 0) : 0 < B x x := by
  refine lt_of_le_of_ne (maximal_nonnegative hs hw hm hx) ?_
  intro he
  apply hn
  intro y
  have hd := B.nondegenerate_restrict_of_disjoint_orthogonal hs.isRefl (negative_disjoint hw)
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hs.isRefl hd
  obtain ⟨z,hz,w,hw',rfl⟩ := Submodule.mem_sup.mp (show y ∈ W ⊔ B.orthogonal W by
    rw [hc.sup_eq_top]; exact Submodule.mem_top)
  rw [map_add,hs.isRefl.eq_zero (hx z hz),zero_add]
  by_contra h
  let t := -(B w w + 1) / (B x w)
  have ht : t * B x w = -(B w w + 1) := div_mul_cancel₀ _ h
  have hp := maximal_nonnegative hs hw hm ((B.orthogonal W).add_mem hw'
    ((B.orthogonal W).smul_mem t hx))
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    ← he,mul_zero,add_zero,hs.eq w x] at hp
  linarith only [maximal_nonnegative hs hw hm hw',hp,ht]

theorem primitive_of_index {Q : SquareForm m} (hs : B.IsSymm) (L : E m →ₗ[ℝ] E n)
    (hl : ∀ y, Q y = B (L y) (L y)) (hi : sigNeg (diagonal B) = sigNeg Q)
    (hx : ∀ y, B x (L y) = 0) (hn : ¬ ∀ y, B x y = 0) : 0 < B x x := by
  obtain ⟨V,he,hv⟩ := exists_finrank_eq_sigNeg_and_negDef Q
  let f := L.comp V.subtype
  have hf (y : V) (hy : y ≠ 0) : B (f y) (f y) < 0 := by
    change B (L y.val) (L y.val) < 0
    rw [← hl,← neg_pos]
    exact hv y hy
  have inj : Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    by_contra h
    have := hf y h
    rw [hy,map_zero] at this
    exact lt_irrefl _ this
  refine maximal_strict (W := LinearMap.range f) hs ?_ ?_ ?_ hn
  · rintro _ ⟨y,rfl⟩ hy
    exact hf _ fun h => hy (h ▸ map_zero f)
  · rw [LinearMap.finrank_range_of_inj inj,hi,he]
  rintro _ ⟨y,rfl⟩
  exact hs.isRefl.eq_zero (hx y.val)

end AlgebraicLifting.GTheorem.McMullen
