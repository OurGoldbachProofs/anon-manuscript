import CondensedDeep.IdentityRank

/-! Splitting a subspace triple and classifying its complementary core. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
namespace CondensedDeep.Grass
open Module Submodule
open scoped Classical
variable {K : Type} [Field K] {V W : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Peels (X : Fin 3 → Submodule K V) : Prop :=
  ∃ L M : Submodule K V, IsCompl L M ∧ finrank K L = 1 ∧
    ∀ i, L ≤ X i ∨ X i ≤ M

lemma peel_at {X : Fin 3 → Submodule K V} (v : V) (U : Submodule K V) (hv : v ∉ U)
    (h : ∀ i, v ∈ X i ∨ X i ≤ U) : Peels X := by
  have hd : Disjoint U (K ∙ v) := disjoint_span_singleton.mpr fun he => (hv he).elim
  obtain ⟨M,hu,hm⟩ := hd.exists_isCompl
  exact ⟨_,M,hm.symm,finrank_span_singleton (fun e => hv (e.symm ▸ U.zero_mem)),
    fun i => (h i).imp (span_singleton_le_iff_mem v (X i)).mpr (fun hi => hi.trans hu)⟩

lemma no_peel_pair {X : Fin 3 → Submodule K V} (h : ¬ Peels X) (i j k : Fin 3)
    (hi : ∀ a, a = i ∨ a = j ∨ a = k) : IsCompl (X i) (X j) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro v hv hw
    by_contra hn
    apply h
    by_cases hk : v ∈ X k
    · refine peel_at v ⊥ (by simpa using hn) fun a => ?_
      rcases hi a with rfl|rfl|rfl <;> exact Or.inl (by assumption)
    refine peel_at v (X k) hk fun a => ?_
    rcases hi a with rfl|rfl|rfl
    · exact Or.inl hv
    · exact Or.inl hw
    exact Or.inr le_rfl
  apply codisjoint_iff_le_sup.mpr
  intro v _
  by_contra hv
  apply h
  by_cases hk : X k ≤ X i ⊔ X j
  · refine peel_at v _ hv fun a => ?_
    rcases hi a with rfl|rfl|rfl
    · exact Or.inr le_sup_left
    · exact Or.inr le_sup_right
    exact Or.inr hk
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬(X k : Set V) ⊆ ↑(X i ⊔ X j) from hk)
  refine peel_at x (X i ⊔ X j) hx' fun a => ?_
  rcases hi a with rfl|rfl|rfl
  · exact Or.inr le_sup_left
  · exact Or.inr le_sup_right
  exact Or.inl hx

def Matches (X : Fin 3 → Submodule K V) (Y : Fin 3 → Submodule K W) : Prop :=
  ∃ e : V ≃ₗ[K] W, ∀ i x, e x ∈ Y i ↔ x ∈ X i

lemma via_charts {P Q : Type} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    {X : Fin 3 → Submodule K V} {Y : Fin 3 → Submodule K W}
    (f : P ≃ₗ[K] V) (g : Q ≃ₗ[K] W) (a : P ≃ₗ[K] Q)
    (h : ∀ i x, g (a x) ∈ Y i ↔ f x ∈ X i) : Matches X Y := by
  refine ⟨f.symm.trans (a.trans g), fun i x => ?_⟩
  simpa only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] using h i (f.symm x)

def chart {X : Fin 3 → Submodule K V} (h : ¬ Peels X) :
    ((V ⧸ X 2) × (V ⧸ X 2)) ≃ₗ[K] V :=
  let e := quotientEquivOfIsCompl (X 2) (X 0) (no_peel_pair h 2 0 1 (by decide))
  let f := quotientEquivOfIsCompl (X 2) (X 1) (no_peel_pair h 2 1 0 (by decide))
  (e.prodCongr f).trans (prodEquivOfIsCompl _ _ (no_peel_pair h 0 1 2 (by decide)))

lemma chart_mem {X : Fin 3 → Submodule K V} (h : ¬ Peels X)
    (x : (V ⧸ X 2) × (V ⧸ X 2)) :
    (chart h x ∈ X 0 ↔ x.2 = 0) ∧ (chart h x ∈ X 1 ↔ x.1 = 0) ∧
    (chart h x ∈ X 2 ↔ x.1 + x.2 = 0) := by
  let e := quotientEquivOfIsCompl (X 2) (X 0) (no_peel_pair h 2 0 1 (by decide))
  let f := quotientEquivOfIsCompl (X 2) (X 1) (no_peel_pair h 2 1 0 (by decide))
  have hd := Submodule.disjoint_def.mp (no_peel_pair h 0 1 2 (by decide)).disjoint
  have he : chart h x = (e x.1).val + (f x.2).val := rfl
  rw [he]
  refine ⟨⟨fun hi => ?_,fun hi => ?_⟩,⟨fun hi => ?_,fun hi => ?_⟩,?_⟩
  · apply f.injective
    rw [map_zero]
    exact Subtype.ext (hd _ (((X 0).add_mem_iff_right (e x.1).property).mp hi) (f x.2).property)
  · rw [hi,map_zero,Submodule.coe_zero,add_zero]
    exact (e x.1).property
  · apply e.injective
    rw [map_zero]
    exact Subtype.ext (hd _ (e x.1).property (((X 1).add_mem_iff_left (f x.2).property).mp hi))
  · rw [hi,map_zero,Submodule.coe_zero,zero_add]
    exact (f x.2).property
  rw [← Submodule.Quotient.mk_eq_zero (X 2),Submodule.Quotient.mk_add]
  simp only [e,f,mk_quotientEquivOfIsCompl_apply]

variable [FiniteDimensional K V] [FiniteDimensional K W]

lemma chart_dim {X : Fin 3 → Submodule K V} (h : ¬ Peels X) :
    finrank K (V ⧸ X 2) + finrank K (V ⧸ X 2) = finrank K V := by
  simpa only [Module.finrank_prod] using (chart h).finrank_eq

lemma core_matches {X : Fin 3 → Submodule K V} {Y : Fin 3 → Submodule K W}
    (hx : ¬ Peels X) (hy : ¬ Peels Y) (h : finrank K V = finrank K W) :
    Matches X Y := by
  let e := LinearEquiv.ofFinrankEq (R := K) (V ⧸ X 2) (W ⧸ Y 2)
    (by have := chart_dim hx; have := chart_dim hy; omega)
  apply via_charts (chart hx) (chart hy) (e.prodCongr e)
  intro i x
  have hu := chart_mem hx x
  have hv := chart_mem hy ((e.prodCongr e) x)
  fin_cases i
  · exact hv.1.trans ((map_eq_zero_iff e e.injective).trans hu.1.symm)
  · exact hv.2.1.trans ((map_eq_zero_iff e e.injective).trans hu.2.1.symm)
  refine hv.2.2.trans (Iff.trans ?_ hu.2.2.symm)
  change e x.1 + e x.2 = 0 ↔ _
  rw [← map_add,map_eq_zero_iff e e.injective]

end CondensedDeep.Grass
