import CondensedDeep.IdentityGrass
import CondensedDeep.IdentityMoment

/-! Reading the maximal-kernel test as the normalized invariant space count. -/

noncomputable section
namespace CondensedDeep.Grass
open scoped Classical
open Module Finset Descent

variable {q r : ℕ} [Fact q.Prime] {V ι : Type} [AddCommGroup V] [Module (ZMod q) V] [Fintype V]

theorem spaces_lower (hq : 3 ≤ q) (hv : finrank (ZMod q) V = 2*r) :
    q^(r^2) ≤ Fintype.card (Spaces q V r) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  suffices h : (q:ℝ)^(r^2) ≤ (Fintype.card (Spaces q V r) : ℝ) by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (framePrice_pos hq (le_refl r))
  rw [spaces_card hv r,show (q:ℝ)^(r^2) = ∏ _ ∈ range r, (q:ℝ)^r by
    rw [prod_const,card_range,← pow_mul,pow_two],framePrice,framePrice,← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi => mul_nonneg (by positivity) (sub_nonneg.mpr
    (pow_le_pow_right₀ hq'.le (mem_range.mp hi).le))) ?_
  intro i hi
  rw [two_mul,pow_add]
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hq'.le (n := r))
    (show 0 ≤ (q:ℝ)^i by positivity)]

theorem stable_count (r : ℕ) (A : Module.End (ZMod q) V) :
    (invariantSpaces r A).card = (univ.filter fun W : Spaces q V r => Stable A W.val).card := by
  symm
  apply card_bij (fun W _ => W.val)
  · intro W hW
    exact mem_filter.mpr ⟨mem_univ _,W.property,(mem_filter.mp hW).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  intro W hW
  obtain ⟨_,hr,hs⟩ := mem_filter.mp hW
  exact ⟨⟨W,hr⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

theorem count_diag (r : ℕ) : (invariantSpaces r (0 : Module.End (ZMod q) V)).card =
    Fintype.card (Spaces q V r) := by
  rw [stable_count]
  have h (W : Spaces q V r) : Stable (0 : Module.End (ZMod q) V) W.val :=
    fun _ _ => by simp
  simp only [h,filter_true,card_univ]

theorem count_upper (r : ℕ) (A : Module.End (ZMod q) V) :
    (invariantSpaces r A).card ≤ Fintype.card (Spaces q V r) := by
  rw [stable_count]
  exact card_le_univ _

lemma test_full (A : ι → ι → Module.End (ZMod q) V) (W : Spaces q V r) (i j : ι) :
    test A r W i j = r ↔ Stable (A i j) W.val := by
  let f := W.val.mkQ.comp ((A i j).domRestrict W.val)
  change finrank (ZMod q) f.ker = r ↔ _
  have h : finrank (ZMod q) f.ker = r ↔ f = 0 := by
    rw [← LinearMap.ker_eq_top,Submodule.eq_top_iff_finrank_eq,W.property]
  rw [h]
  constructor
  · intro hf x hx
    exact (Submodule.Quotient.mk_eq_zero W.val).mp
      (show f ⟨x,hx⟩ = 0 by rw [hf]; rfl)
  intro hs
  apply LinearMap.ext
  intro x
  exact (Submodule.Quotient.mk_eq_zero W.val).mpr (hs _ x.property)

theorem mean_collision (A : ι → ι → Module.End (ZMod q) V) (r : ℕ) :
    mean (test A) r (fun z => if z = r then 1 else 0) =
      (fun i j => ((invariantSpaces r (A i j)).card:ℝ) / Fintype.card (Spaces q V r)) := by
  funext i j
  rw [mean,stable_count,div_eq_inv_mul]
  simp only [test_full,sum_boole]

end CondensedDeep.Grass
