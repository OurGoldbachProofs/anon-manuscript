import CondensedAnalytic.OperatorIdeals.C3GeoSplit

/-! Representatives of isotropic lines and the five-dimensional complements. -/
noncomputable section
open Finset Module Submodule
namespace CondensedAnalytic.OperatorIdeals.C3
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {R : Finset E}

structure Lines (B : LinearMap.BilinForm (ZMod p) E) (R : Finset E) : Prop where
  valid : ∀ x ∈ R, x ≠ 0 ∧ B x x = 0
  unique : ∀ x ∈ R, ∀ y ∈ R, ∀ c : ZMod p, y = c • x → y = x
  full : ∀ x, x ≠ 0 → B x x = 0 → ∃ y ∈ R, ∃ c : ZMod p, x = c • y

lemma choose_lines [Fintype E] (B : LinearMap.BilinForm (ZMod p) E) :
    ∃ R : Finset E, Lines B R := by
  classical
  let s := univ.filter fun x => x ≠ 0 ∧ B x x = 0
  let U := s.image (fun x => (ZMod p) ∙ x)
  have hk (u : ↥U) : ∃ k ∈ s, (ZMod p) ∙ k = u.val := mem_image.mp u.property
  choose k hks hku using hk
  refine ⟨univ.image k,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (hks u)).2
  · intro x hx y hy c he
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    have hc : c ≠ 0 := by
      rintro rfl
      exact (mem_filter.mp (hks v)).2.1 (he.trans (zero_smul _ _))
    have huv : v = u := by
      apply Subtype.ext
      rw [← hku v,← hku u,he,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]
    rw [huv]
  intro x hx hb
  let u : ↥U := ⟨(ZMod p) ∙ x,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx,hb⟩)⟩
  obtain ⟨c,hc⟩ := span_singleton_eq_span_singleton.mp
    (show (ZMod p) ∙ k u = (ZMod p) ∙ x from hku u)
  exact ⟨_,mem_image_of_mem k (mem_univ u),c,hc.symm⟩

def cone [Fintype E] [DecidableEq E] (B : LinearMap.BilinForm (ZMod p) E) :=
  (univ.filter fun x => B x x = 0).erase 0

lemma mem_cone [Fintype E] [DecidableEq E] (x : E) :
    x ∈ cone B ↔ x ≠ 0 ∧ B x x = 0 := by simp [cone]

lemma card_cone [Fintype E] [DecidableEq E] (B : LinearMap.BilinForm (ZMod p) E) :
    (cone B).card = (univ.filter fun x => B x x = 0).card - 1 :=
  card_erase_of_mem (by simp)

lemma Lines.card [Fintype E] [DecidableEq E] (h : Lines B R) :
    R.card * (p-1) = (cone B).card := by
  let f (z : ↥R × (ZMod p)ˣ) : ↥(cone B) :=
    ⟨(z.2 : ZMod p) • z.1.val,(mem_cone _).mpr
      ⟨smul_ne_zero z.2.ne_zero (h.valid _ z.1.property).1,by
        simp [(h.valid _ z.1.property).2]⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x,u⟩ ⟨y,v⟩ he
      have he' : (u:ZMod p) • x.val = (v:ZMod p) • y.val := congrArg Subtype.val he
      have hyx : y = x := by
        apply Subtype.ext
        apply h.unique _ x.property _ y.property ((v:ZMod p)⁻¹ * (u:ZMod p))
        rw [mul_smul,he',inv_smul_smul₀ v.ne_zero]
      subst y
      have huv : u = v := Units.ext (smul_left_injective (ZMod p) (h.valid _ x.property).1 he')
      rw [huv]
    · rintro ⟨x,hx⟩
      obtain ⟨hx',hb⟩ := (mem_cone _).mp hx
      obtain ⟨y,hy,c,hc⟩ := h.full x hx' hb
      have hc' : c ≠ 0 := by rintro rfl; exact hx' (hc.trans (zero_smul _ _))
      exact ⟨(⟨y,hy⟩,Units.mk0 c hc'),Subtype.ext hc.symm⟩
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_units,ZMod.card] using
    Fintype.card_congr (Equiv.ofBijective f hf)

lemma Lines.bounds [Fintype E] [DecidableEq E] (h : Lines B R) (hp : 3 ≤ p)
    (hb : (univ.filter fun x => B x x = 0).card = p^6) :
    p^5 ≤ Fintype.card ↥R ∧ Fintype.card ↥R ≤ 2*p^5 := by
  have he := h.card
  rw [card_cone,hb] at he
  have hp' : 1 ≤ p := by omega
  have hp5 : 1 ≤ p^5 := one_le_pow₀ hp'
  rw [Fintype.card_coe]
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
    rw [he,Nat.mul_sub,mul_one,← pow_succ]
    exact Nat.sub_le_sub_left hp5 _
  · apply le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
    rw [he,mul_comm 2,mul_assoc]
    exact (Nat.sub_le _ _).trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega))

structure Slice (B : LinearMap.BilinForm (ZMod p) E) (x : E) where
  T : Submodule (ZMod p) E
  rank : finrank (ZMod p) T = 5
  nondeg : (B.restrict T).Nondegenerate
  reduce : ∀ y : E, B y x = 0 → ∃! u : T, ∃ c : ZMod p, y = u.val + c • x
  ortho : ∀ u : T, B u.val x = 0

def Lines.slices [Fintype E] (h : Lines B R) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (x : ↥R) : Slice B x.val :=
  Classical.choice (by
    obtain ⟨T,ht,hb',hu,he⟩ :=
      split_isotropic hs hb (h.valid _ x.property).1 (h.valid _ x.property).2
    exact ⟨⟨T,by omega,hb',hu,he⟩⟩)

theorem Slice.clear {x : E} (s : Slice B x) (v : s.T) {c : ZMod p}
    (hv : v.val = c • x) : v = 0 := by
  have h := s.reduce v.val (s.ortho v)
  exact h.unique ⟨0,by simp⟩ ⟨c,by simpa using hv⟩

theorem Slice.no_multiple {x : E} (s : Slice B x) (hx : x ≠ 0)
    (v : s.T) (hv : v ≠ 0) (a b : ZMod p)
    (h : a • x + b • v.val = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    apply hv
    apply s.clear v (c := b⁻¹ * (-a))
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right h,inv_smul_smul₀ hn]
  rw [hb,zero_smul,add_zero] at h
  exact ⟨(smul_eq_zero.mp h).resolve_right hx,hb⟩

end CondensedAnalytic.OperatorIdeals.C3
