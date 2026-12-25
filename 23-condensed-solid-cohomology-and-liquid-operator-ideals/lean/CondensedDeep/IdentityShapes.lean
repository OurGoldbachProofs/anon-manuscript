import CondensedDeep.IdentityTriple

/-! One-dimensional summands, with the eight possible membership patterns. -/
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
  {X : Fin 3 → Submodule K V} {Y : Fin 3 → Submodule K W}
  {L M : Submodule K V} {P Q : Submodule K W} {b : Fin 8}

def shape : Fin 8 ≃ (Fin 3 → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def Rest (X : Fin 3 → Submodule K V) (M : Submodule K V) (i : Fin 3) : Submodule K M :=
  (X i).comap M.subtype

def Available (b : Fin 8) (X : Fin 3 → Submodule K V) : Prop :=
  ∃ (v : V) (U : Submodule K V), v ∉ U ∧
    ∀ i, (shape b i = true → v ∈ X i) ∧ (shape b i = false → X i ≤ U)

structure Splits (b : Fin 8) (X : Fin 3 → Submodule K V) (L M : Submodule K V) : Prop where
  compl : IsCompl L M
  dim : finrank K L = 1
  yes : ∀ i, shape b i = true → L ≤ X i
  no : ∀ i, shape b i = false → X i ≤ M

lemma split_of_available (h : Available b X) : ∃ L M, Splits b X L M := by
  obtain ⟨v,U,hv,h⟩ := h
  have hd : Disjoint U (K ∙ v) := disjoint_span_singleton.mpr fun he => (hv he).elim
  obtain ⟨M,hu,hm⟩ := hd.exists_isCompl
  refine ⟨_,M,hm.symm,finrank_span_singleton (fun e => hv (e.symm ▸ U.zero_mem)),?_,?_⟩
  · exact fun i hi => (span_singleton_le_iff_mem ..).mpr ((h i).1 hi)
  exact fun i hi => ((h i).2 hi).trans hu

lemma Splits.lift {c : Fin 8} (h : Splits b X L M) (ha : Available c (Rest X M)) :
    Available c X := by
  obtain ⟨v,U,hv,hc⟩ := ha
  let p := M.projectionOnto L h.compl.symm
  refine ⟨v.val,U.comap p,?_,fun i => ⟨fun hi => (hc i).1 hi,?_⟩⟩
  · rw [mem_comap,show p v.val = v from projectionOnto_apply_left _ _]
    exact hv
  intro hi x hx
  apply (hc i).2 hi
  change (p x).val ∈ X i
  cases he : shape b i with
  | false =>
    have hp : p x = ⟨x,h.no i he hx⟩ := projectionOnto_apply_of_mem_left _ _
    rw [hp]
    exact hx
  | true =>
    have hp : x - (p x).val ∈ L := sub_projection_mem h.compl.symm x
    simpa only [sub_sub_cancel] using (X i).sub_mem hx (h.yes i he hp)

lemma Splits.mem (h : Splits b X L M) (i : Fin 3) (x : L × M) :
    prodEquivOfIsCompl L M h.compl x ∈ X i ↔
      (shape b i = false → x.1 = 0) ∧ x.2 ∈ Rest X M i := by
  change x.1.val + x.2.val ∈ X i ↔ _ ∧ x.2.val ∈ X i
  cases he : shape b i with
  | true =>
    simp only [Bool.true_eq_false, false_implies, true_and,
      (X i).add_mem_iff_right (h.yes i he x.1.property)]
  | false =>
    simp only [true_implies]
    constructor
    · intro hi
      have hm := (M.add_mem_iff_left x.2.property).mp (h.no i he hi)
      have hz := disjoint_def.mp h.compl.disjoint _ x.1.property hm
      exact ⟨coe_eq_zero.mp hz,by simpa only [hz,zero_add] using hi⟩
    rintro ⟨hz,hx⟩
    simpa only [hz,Submodule.coe_zero,zero_add] using hx

lemma Splits.glue [FiniteDimensional K V] [FiniteDimensional K W] (h : Splits b X L M) (k : Splits b Y P Q)
    (hu : Matches (Rest X M) (Rest Y Q)) : Matches X Y := by
  obtain ⟨e,he⟩ := hu
  let f := LinearEquiv.ofFinrankEq (R := K) L P (h.dim.trans k.dim.symm)
  apply via_charts (prodEquivOfIsCompl _ _ h.compl)
    (prodEquivOfIsCompl _ _ k.compl) (f.prodCongr e)
  intro i x
  rw [k.mem,h.mem]
  change ((shape b i = false → f x.1 = 0) ∧ e x.2 ∈ Rest Y Q i) ↔ _
  rw [map_eq_zero_iff f f.injective,he]

variable [FiniteDimensional K V]

lemma Splits.rest_dim (h : Splits b X L M) : finrank K M + 1 = finrank K V := by
  rw [← h.dim]
  exact finrank_add_eq_of_isCompl h.compl.symm

lemma available_of_peels (hx : Peels X) : ∃ b, Available b X := by
  obtain ⟨L,M,h,hL,hs⟩ := hx
  have ht : Nontrivial L := Module.finrank_pos_iff.mp (by rw [hL]; decide : 0 < finrank K L)
  obtain ⟨x,hx⟩ := exists_ne (0 : L)
  let bits (i : Fin 3) := decide (L ≤ X i)
  refine ⟨shape.symm bits,x.val,M,fun he =>
    hx (coe_eq_zero.mp (disjoint_def.mp h.disjoint _ x.property he)),fun i => ?_⟩
  simp only [Equiv.apply_symm_apply,bits,decide_eq_true_eq,decide_eq_false_iff_not]
  exact ⟨fun h => h x.property, fun h => (hs i).resolve_left h⟩

end CondensedDeep.Grass
