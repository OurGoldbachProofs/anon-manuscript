import CondensedAnalytic.OperatorIdeals.C3Strata

/-! Projective incidence estimates for the spectral layers.
On each parallel line in a nonisotropic direction a quadratic form has
at most two zeros. Counting translates avoids choosing a complementary plane. -/
noncomputable section
namespace CondensedAnalytic.OperatorIdeals.Geometry
open Module Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
  {B : LinearMap.BilinForm (ZMod p) E} {W : Submodule (ZMod p) E}

lemma odd_two (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have h := ZMod.val_natCast_of_lt (n := p) (a := 2) hp
  norm_num at h
  exact fun e => by simp [e] at h

lemma anisotropic_direction (hp : 3 ≤ p) (hs : B.IsSymm) (hw : ¬ Totally B W) :
    ∃ v : W, B v v ≠ 0 := by
  by_contra! h
  apply hw
  intro x hx y hy
  have hh := h (⟨x+y,W.add_mem hx hy⟩ : W)
  change B (x+y) (x+y) = 0 at hh
  simp only [map_add,LinearMap.add_apply,hs.eq y x,
    (show B x x = 0 from h ⟨x,hx⟩),(show B y y = 0 from h ⟨y,hy⟩),zero_add,add_zero] at hh
  exact (mul_eq_zero.mp ((two_mul _).trans hh)).resolve_left (odd_two hp)

lemma quadratic_cap {a b c : ZMod p} (ha : a ≠ 0) :
    (univ.filter fun t : ZMod p => a*t^2+b*t+c = 0).card ≤ 2 := by
  let S := univ.filter fun t : ZMod p => a*t^2+b*t+c = 0
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · change S.card ≤ 2
    simp [h]
  refine (card_le_card (show S ⊆ {x,-b/a-x} from ?_)).trans card_le_two
  intro y hy
  have hf : (y-x)*(a*(y+x)+b) = 0 := by
    linear_combination (mem_filter.mp hy).2 - (mem_filter.mp hx).2
  rcases mul_eq_zero.mp hf with h|h
  · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
  refine mem_insert.mpr (Or.inr (mem_singleton.mpr ?_))
  rw [eq_sub_iff_add_eq,eq_div_iff ha]
  linear_combination h

lemma along_line {v : E} (hv : B v v ≠ 0) (y : E) :
    (univ.filter fun c : ZMod p => B (y+c • v) (y+c • v) = 0).card ≤ 2 := by
  refine (card_le_card ?_).trans (quadratic_cap (b := B y v + B v y) (c := B y y) hv)
  intro x hx
  have he := (mem_filter.mp hx).2
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at he
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  linear_combination he

variable [Fintype E]

lemma iso_count (hp : 3 ≤ p) (hs : B.IsSymm) (hw : ¬ Totally B W) :
    (univ.filter (fun x : W => B x x = 0)).card * p ≤ 2 * p ^ finrank (ZMod p) W := by
  obtain ⟨v,hv⟩ := anisotropic_direction hp hs hw
  let S := (univ.filter (fun x : W => B x x = 0)) ×ˢ (univ : Finset (ZMod p))
  let f (a : W × ZMod p) := a.1 - a.2 • v
  have hc (y : W) (_ : y ∈ univ) : (S.filter fun a => f a = y).card ≤ 2 := by
    refine (card_le_card_of_injOn (fun a => a.2) ?_ ?_).trans (along_line hv y)
    · intro a ha
      obtain ⟨ha,hf⟩ := mem_filter.mp ha
      have he : a.1 = y+a.2 • v := sub_eq_iff_eq_add.mp hf
      have hh : B a.1 a.1 = 0 := (mem_filter.mp (mem_product.mp ha).1).2
      rw [he] at hh
      exact mem_filter.mpr ⟨mem_univ _,hh⟩
    intro a ha b hb h
    have he : a.2 = b.2 := h
    have h₁ : a.1 = y+a.2 • v := sub_eq_iff_eq_add.mp (mem_filter.mp ha).2
    have h₂ : b.1 = y+b.2 • v := sub_eq_iff_eq_add.mp (mem_filter.mp hb).2
    exact Prod.ext (by rw [h₁,h₂,he]) he
  have h := card_le_mul_card_image_of_maps_to (s := S) (f := f) (t := univ)
    (fun _ _ => mem_univ _) 2 hc
  simpa only [S,card_product,card_univ,Module.card_eq_pow_finrank (K := ZMod p) (V := W),
    ZMod.card] using h

end CondensedAnalytic.OperatorIdeals.Geometry
