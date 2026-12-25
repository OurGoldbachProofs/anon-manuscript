import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SelmerDescent.Forest
open Module LinearMap
open scoped Classical
noncomputable section
local notation "k" => ZMod 2

/-- Vertices carrying single leaves are marked, including the root. -/
structure Tree (V : Type) where
  root : V
  up : V → V
  depth : V → ℕ
  desc : ∀ v, v ≠ root → depth (up v) < depth v
  mark : V → Prop
  base : mark root

variable {V : Type} (T : Tree V)
abbrev Visible := {v // T.mark v ∧ v ≠ T.root}
abbrev Edge := {v // v ≠ T.root}

def observe : (V → k) →ₗ[k] (Visible T → k) where
  toFun f v := f v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Root fixed to zero. Unselected edges have zero increment. -/
def potentials (S : Set (Edge T)) : Submodule k (V → k) where
  carrier := {f | f T.root = 0 ∧ ∀ e : Edge T, e ∉ S → f e.val = f (T.up e.val)}
  zero_mem' := ⟨rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,k'⟩
    exact ⟨by simp [hf,hg], fun e he => by simp [h e he,k' e he]⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨by simp [hf], fun e he => by simp [h e he]⟩

def cuts (S : Set (Edge T)) := (potentials T S).map (observe T)

theorem unrestricted : cuts T Set.univ = ⊤ := by
  apply top_unique
  intro f _
  refine ⟨fun v => if h : T.mark v ∧ v ≠ T.root then f ⟨v,h⟩ else 0,
    ⟨by simp, fun e h => (h (Set.mem_univ e)).elim⟩,?_⟩
  funext v
  simp [observe,v.property]

variable [Fintype V]

theorem leaf_rank : finrank k (cuts T Set.univ) = Fintype.card {v // T.mark v} - 1 := by
  rw [unrestricted, finrank_top, finrank_pi]
  let r : {v // T.mark v} := ⟨T.root,T.base⟩
  let e : Visible T ≃ {v : {v // T.mark v} // v ≠ r} :=
    { toFun := fun v => ⟨⟨v.val,v.property.1⟩,fun h => v.property.2 (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.val.val,v.val.property,fun h => v.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl (· = r)]
  simp

/-- The extra root coordinate of the gradient is the initial value. -/
def gradient : (V → k) →ₗ[k] (V → k) where
  toFun f v := if v = T.root then f v else f v - f (T.up v)
  map_add' f g := by
    funext v
    simp only [Pi.add_apply]
    split_ifs <;> abel
  map_smul' c f := by
    funext v
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_sub]

omit [Fintype V] in
theorem gradient_injective : Function.Injective (gradient T) := by
  intro f g h
  funext v
  induction v using WellFounded.induction (measure T.depth).wf with
  | h v ih =>
    have hv := congrFun h v
    by_cases e : v = T.root
    · simpa [gradient,e] using hv
    have he := ih (T.up v) (T.desc v e)
    simpa [gradient,e,he] using hv

def integrate := (LinearEquiv.ofBijective (gradient T)
  ⟨gradient_injective T, LinearMap.surjective_of_injective (gradient_injective T)⟩).symm

lemma inversion (f : V → k) : gradient T (integrate T f) = f :=
  (integrate T).symm_apply_apply f

/-- Unit increment at precisely this edge gives the subtree column. -/
def column (e : Edge T) := observe T (integrate T (Pi.single e.val 1))

theorem edge_span (S : Set (Edge T)) : cuts T S = Submodule.span k (column T '' S) := by
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    have exp := (Pi.basisFun k V).sum_equivFun (gradient T f)
    have eq := congrArg ((observe T).comp (integrate T).toLinearMap) exp
    rw [map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, show integrate T (gradient T f) = f from
      (integrate T).apply_symm_apply f] at eq
    rw [← eq]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [map_smul, Pi.basisFun_apply]
    by_cases h : ∃ e ∈ S, (e : Edge T).val = v
    · obtain ⟨e,he,rfl⟩ := h
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e,he,rfl⟩)
    have hz : gradient T f v = 0 := by
      by_cases e : v = T.root
      · subst v
        simp [gradient,hf.1]
      · have h' := hf.2 ⟨v,e⟩ (fun h' => h ⟨⟨v,e⟩,h',rfl⟩)
        simpa [gradient,e,sub_eq_zero] using h'
    simp [hz]
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    refine ⟨integrate T (Pi.single e.val 1), ⟨?_,?_⟩,rfl⟩
    · have h := congrFun (inversion T (Pi.single e.val 1)) T.root
      simpa [gradient,Pi.single_eq_of_ne (Ne.symm e.property)] using h
    · intro i hi
      have ne : i.val ≠ e.val := fun h => hi ((Subtype.ext h : i = e).symm ▸ he)
      have h := congrFun (inversion T (Pi.single e.val 1)) i.val
      simpa [gradient,i.property,Pi.single_eq_of_ne ne,sub_eq_zero] using h

/-- At every unmarked vertex all incident edges have its color. The root
color is irrelevant. -/
theorem color_split (c : V → Bool)
    (hc : ∀ e : Edge T, ¬ T.mark (T.up e.val) → c e.val = c (T.up e.val)) :
    cuts T Set.univ = cuts T {e | c e.val = true} ⊔ cuts T {e | c e.val = false} ∧
    Disjoint (cuts T {e | c e.val = true}) (cuts T {e | c e.val = false}) := by
  constructor
  · have hu : (Set.univ : Set (Edge T)) =
        {e | c e.val = true} ∪ {e | c e.val = false} := by
      ext e
      cases h : c e.val <;> simp [h]
    rw [hu, edge_span, edge_span, edge_span, Set.image_union, Submodule.span_union]
  rw [Submodule.disjoint_def]
  rintro _ ⟨f,hf,rfl⟩ ⟨g,hg,h⟩
  have hm (v : V) (hv : T.mark v) : g v = f v := by
    by_cases e : v = T.root
    · rw [e, hf.1,hg.1]
    exact congrFun h ⟨v,hv,e⟩
  have z (v : V) : if c v then g v = 0 else f v = 0 := by
    induction v using WellFounded.induction (measure T.depth).wf with
    | h v ih =>
      by_cases e : v = T.root
      · subst v
        split <;> first | exact hf.1 | exact hg.1
      have hp := ih (T.up v) (T.desc v e)
      have hc' : if c v then g (T.up v) = 0 else f (T.up v) = 0 := by
        by_cases hh : T.mark (T.up v)
        · rw [hm _ hh] at hp ⊢
          simpa using hp
        · rw [hc ⟨v,e⟩ hh]
          exact hp
      cases hv : c v
      · simpa [hv] using (hf.2 ⟨v,e⟩ (by simp [hv])).trans (by simpa [hv] using hc')
      · simpa [hv] using (hg.2 ⟨v,e⟩ (by simp [hv])).trans (by simpa [hv] using hc')
  funext v
  have h' := z v.val
  rw [hm _ v.property.1] at h'
  simpa [observe] using h'

end
end SelmerDescent.Forest
