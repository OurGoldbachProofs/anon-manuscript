import CondensedAnalytic.OperatorIdeals.C4GeomSlice

/-! Maximal totally isotropic spaces and their hyperplane sections. -/
noncomputable section
open Finset Module Submodule
open scoped Classical
namespace CondensedAnalytic.OperatorIdeals.Further
open CondensedAnalytic.OperatorIdeals.C3
variable {p : ℕ} [Fact p.Prime] {E : Type} [AddCommGroup E] [Module (ZMod p) E]
    {B : LinearMap.BilinForm (ZMod p) E} {U : Submodule (ZMod p) E}

def NullSpace (B : LinearMap.BilinForm (ZMod p) E) (U : Submodule (ZMod p) E) :=
  ∀ x ∈ U, ∀ y ∈ U, B x y = 0

lemma null_extend {x : E} (hs : B.IsSymm) (hu : NullSpace B U)
    (hx : B x x = 0) (hw : ∀ y ∈ U, B x y = 0) :
    NullSpace B (U ⊔ (ZMod p) ∙ x) := by
  intro y hy z hz
  obtain ⟨u,hu',v,hv,rfl⟩ := mem_sup.mp hy
  obtain ⟨w,hw',r,hr,rfl⟩ := mem_sup.mp hz
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hr
  simp [hw _ hw',hs.eq u x,hw _ hu',hu _ hu' _ hw',hx]

def base (U : Submodule (ZMod p) E) (B : LinearMap.BilinForm (ZMod p) E) (x : E) :=
  (LinearMap.ker ((B x).domRestrict U)).map U.subtype

lemma base_mem {x y : E} : y ∈ base U B x ↔ y ∈ U ∧ B x y = 0 := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    exact ⟨v.property,LinearMap.mem_ker.mp hv⟩
  rintro ⟨hy,h⟩
  exact mem_map.mpr ⟨⟨y,hy⟩,LinearMap.mem_ker.mpr h,rfl⟩

variable [Fintype E]

lemma rank_extend {x : E} (hx : x ∉ U) :
    finrank (ZMod p) (U ⊔ (ZMod p) ∙ x : Submodule (ZMod p) E) = finrank (ZMod p) U + 1 := by
  have hdis : Disjoint U ((ZMod p) ∙ x) := disjoint_span_singleton.mpr fun h => (hx h).elim
  have h := finrank_sup_add_finrank_inf_eq U ((ZMod p) ∙ x)
  have hx' : x ≠ 0 := fun he => hx (he.symm ▸ U.zero_mem)
  rw [disjoint_iff.mp hdis,finrank_bot,add_zero,finrank_span_singleton hx'] at h
  exact h

theorem witt {m : ℕ} (hp : 3 ≤ p) (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 2*m+1) :
    ∃ U : Submodule (ZMod p) E, finrank (ZMod p) U = m ∧ NullSpace B U := by
  induction m generalizing E with
  | zero =>
    refine ⟨⊥,finrank_bot _ _,fun x hx _ _ => ?_⟩
    rw [show x = 0 from hx]
    simp
  | succ m ih =>
    have hc : 0 < (cone B).card := by
      rw [card_cone,odd_zeros hp hs hb hd]
      exact Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
    obtain ⟨x,hx⟩ := card_pos.mp hc
    obtain ⟨hx',hxx⟩ := (mem_cone _).mp hx
    obtain ⟨T,ht,hb',hred,horth⟩ := split_isotropic hs hb hx' hxx
    obtain ⟨V,hv,hV⟩ := ih (hs.restrict T) hb' (by omega)
    let W := V.map T.subtype
    have hw : x ∉ W := by
      intro hh
      obtain ⟨y,_,hy⟩ := mem_map.mp hh
      have hz : y = 0 := (hred x hxx).unique ⟨0,by simpa using hy.symm⟩ ⟨1,by simp⟩
      exact hx' (hy.symm.trans (by rw [hz,map_zero]))
    have hn : NullSpace B W := by
      intro u hu v hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
      exact hV _ ha _ hb
    refine ⟨W ⊔ (ZMod p) ∙ x,?_,null_extend hs hn hxx ?_⟩
    · rw [rank_extend hw,show W = _ from rfl,finrank_map_subtype_eq,hv]
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_map.mp hy
    exact (hs.eq x _).trans (horth a)

lemma transverse (hs : B.IsSymm) (hb : B.Nondegenerate)
    (hd : finrank (ZMod p) E = 7) (hr : finrank (ZMod p) U = 3)
    (hu : NullSpace B U) {x : E} (hx : x ∉ U) (hx' : B x x = 0) :
    (B x).domRestrict U ≠ 0 := by
  intro he
  let V := U ⊔ (ZMod p) ∙ x
  have hn : NullSpace B V :=
    null_extend hs hu hx' (fun y hy => LinearMap.congr_fun he (⟨y,hy⟩ : U))
  have hle : V ≤ B.orthogonal V := fun y hy =>
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun z hz => hn _ hz _ hy
  have hh := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal hb,hd,show V = _ from rfl,rank_extend hx,hr] at hh
  exact (by decide : ¬ 3+1 ≤ 7-(3+1)) hh

lemma base_rank (hr : finrank (ZMod p) U = 3) {x : E} (h : (B x).domRestrict U ≠ 0) :
    finrank (ZMod p) (base U B x) = 2 := by
  rw [base,finrank_map_subtype_eq]
  have he := ((B x).domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero h),
    finrank_top,Module.finrank_self,hr] at he
  omega

end CondensedAnalytic.OperatorIdeals.Further
