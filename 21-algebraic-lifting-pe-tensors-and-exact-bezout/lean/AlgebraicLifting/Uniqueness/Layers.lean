import AlgebraicLifting.Uniqueness.Supports

/-! Outer prisms for mixed addition and disjoint inner prisms for dilation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Uniqueness
open MeasureTheory Filter Topology Finset MixedVolume AlgebraicLifting.Convex LogConcave
open scoped Pointwise
namespace Supports
variable {n : ℕ} {ρ : Type} {L : ρ → (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ}
variable {e : ρ → FacetCoordinates n} {h k : ρ → ℝ} {u : ρ → Fin n → ℝ}
variable {t δ a : ℝ}

theorem depth {z b k : ℝ} (ha : 0 < a) (hk : 0 < k) (ht : a*δ = t)
    (hz : z ∈ Set.Ioc b (b+t*k)) :
    ∃ s ∈ Set.Icc 0 δ, a * (s*k) = z-b := by
  have h := mul_pos ha hk
  refine ⟨(z-b)/(a*k),⟨(div_pos (sub_pos.mpr hz.1) h).le,(div_le_iff₀ h).mpr ?_⟩,?_⟩
  · rw [← mul_assoc,mul_comm δ,ht]
    exact sub_le_iff_le_add'.mpr hz.2
  rw [← mul_assoc,mul_comm a,mul_assoc,div_mul_cancel₀ _ h.ne']

theorem upper_layer (he : adapted L e) (hk : ∀ i, 0 < k i)
    (hm : ∀ s ∈ Set.Icc 0 δ, ∀ i j, j ≠ i → L j (e i (h i - s*k i,u i)) + δ*k j ≤ h j)
    (ht : 0 < t) (ha : 0 < a) (hat : a*δ = t) :
    (region L h + t • region L k) \ region L h ⊆
      ⋃ i, prism (e i) (h i) (t*k i) (shiftedScale (base L e h i) (u i) (1+a) (-a)) := by
  rintro _ ⟨⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,hn⟩
  change ¬ ∀ i, L i (x+t • y) ≤ h i at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have hxy (j) : L j (x+t • y) ≤ h j + t*k j := by
    rw [map_add,map_smul,smul_eq_mul]
    exact add_le_add (hx j) (mul_le_mul_of_nonneg_left (hy j) ht.le)
  apply Set.mem_iUnion.mpr
  refine ⟨i,?_⟩
  change x+t • y ∈ _
  generalize hx' : x + t • y = w at hi hxy ⊢
  obtain ⟨⟨z,v⟩,rfl⟩ := (e i).surjective w
  have hz : z ∈ Set.Ioc (h i) (h i+t*k i) := by rw [← he i z v]; exact ⟨hi,hxy i⟩
  obtain ⟨s,hs,hs'⟩ := depth ha (hk i) hat hz
  rw [prism,Set.mem_preimage,LinearEquiv.symm_apply_apply]
  refine ⟨hz,?_⟩
  let y' := (1+a)⁻¹ • (v + a • u i)
  have hy' : (1+a) • y' = v + a • u i := smul_inv_smul₀ (by positivity) _
  have eq : (1+a) • (h i,y') = (z,v) + a • (h i - s*k i,u i) := by
    refine Prod.ext ?_ hy'
    change (1+a)*h i = z+a*(h i-s*k i)
    linarith only [hs']
  change v ∈ (fun w => -a • u i + w) '' ((1+a) • base L e h i)
  refine ⟨_,Set.mem_smul_set.mpr ⟨y',?_,rfl⟩,?_⟩
  · intro j
    by_cases hji : j = i
    · subst j; exact (he _ _ _).le
    apply le_of_mul_le_mul_left _ (show 0 < 1+a by positivity)
    rw [← smul_eq_mul,← map_smul,← map_smul,eq,map_add,map_smul,map_add,map_smul,smul_eq_mul]
    have hm' := mul_le_mul_of_nonneg_left (hm s hs i j hji) ha.le
    rw [mul_add,← mul_assoc,hat] at hm'
    linarith only [hm',hxy j]
  simp [hy',neg_smul,add_comm v]

theorem lower_layer (he : adapted L e) (hh : ∀ i, 0 < h i)
    (hm : ∀ s ∈ Set.Icc 0 δ, ∀ i j, j ≠ i → L j (e i (h i + s*h i,u i)) ≤ h j)
    (ha : 0 < a) (ha' : a ≤ 1) (hat : a*δ = t) (i : ρ) {x}
    (hx : x ∈ prism (e i) (h i) (t*h i) (shiftedScale (base L e h i) (u i) (1-a) a)) :
    L i x ∈ Set.Ioc (h i) (h i+t*h i) ∧ ∀ j, j ≠ i → L j x ≤ h j := by
  obtain ⟨⟨z,v⟩,rfl⟩ := (e i).surjective x
  rw [prism,Set.mem_preimage,LinearEquiv.symm_apply_apply] at hx
  obtain ⟨hz,hv⟩ := hx
  obtain ⟨s,hs,hs'⟩ := depth ha (hh i) hat hz
  change v ∈ (fun w => a • u i + w) '' ((1-a) • base L e h i) at hv
  obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hv
  rw [he]
  refine ⟨hz,fun j hji => ?_⟩
  have eq : (z,a • u i + (1-a) • y) = a • (h i + s*h i,u i) + (1-a) • (h i,y) := by
    refine Prod.ext ?_ rfl
    change z = a*(h i+s*h i)+(1-a)*h i
    linarith only [hs']
  rw [eq,map_add,map_smul,map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hm s hs i j hji) ha.le,
    mul_le_mul_of_nonneg_left (hy j) (sub_nonneg.mpr ha')]

end Supports
end AlgebraicLifting.Uniqueness
