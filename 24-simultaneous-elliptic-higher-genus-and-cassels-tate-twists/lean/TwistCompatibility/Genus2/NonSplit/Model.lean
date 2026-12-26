import TwistCompatibility.Genus2.NonSplit.Census
import TwistCompatibility.Genus2.NonSplit.Norm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TwistCompatibility.Genus2.NonSplit
open Family Module
local notation "F" => ZMod 2

open Polynomial
variable {K E I : Type} [Field K] [Field E] [Algebra K E] [Fintype I]
  {f : I → K[X]} {q : Bool}

theorem model_exists (hc : Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hs : (∏ i, f i).Separable) (hd : (∏ i, f i).natDegree = if q then 5 else 6)
    (he : ((∏ i, f i).map (algebraMap K E)).Splits) :
    Nonempty (Roots f q E) := by
  classical
  let S := ((∏ i, f i).aroots E).toFinset.image (@some E)
  have hc' : S.card = if q then 5 else 6 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective E),
      Multiset.toFinset_card_of_nodup (nodup_roots hs.map),← he.natDegree_eq_card_roots,
      natDegree_map,hd]
  have hn : none ∉ S := by simp [S]
  let T := if q then insert none S else S
  have ht : T.card = 6 := by
    unfold T
    cases q <;> simp_all only [Bool.false_eq_true,↓reduceIte,Finset.card_insert_of_notMem hn]
  have hb (x : Option E) : x ∈ T ↔ Branch f q x := by
    cases x <;> cases q <;> simp [T,S,Branch,hs.ne_zero]
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ht)).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_,hc⟩
  intro x
  rw [← hb]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  intro hx
  exact ⟨e.symm ⟨x,hx⟩,by simp⟩

theorem polynomial_split (R : Roots f q E) (hn : (∏ i, f i) ≠ 0)
    (he : ((∏ i, f i).map (algebraMap K E)).Splits) :
    R.Split ↔ (∏ i, f i).Splits := by
  constructor
  · intro h
    apply Splits.of_splits_map _ he
    intro x hx
    obtain ⟨i,hi⟩ := (R.exactRoots (some x)).mpr (mem_aroots.mp hx).2
    exact h i x hi
  intro h i x hx
  have hy := (R.exactRoots _).mp (Set.mem_range_self i)
  rw [hx] at hy
  change aeval x (∏ i, f i) = 0 at hy
  exact h.mem_range_of_isRoot hn (by rw [IsRoot.def,eval_map,← aeval_def]; exact hy)

theorem no_transfer (hc : Pairwise (fun i j => IsCoprime (f i) (f j)))
    (hs : (∏ i, f i).Separable) (hd : (∏ i, f i).natDegree = if q then 5 else 6)
    (hn : ¬ (∏ i, f i).Splits) :
    ∃ R : Roots f q (∏ i, f i).SplittingField, ∀ S : Set (Fiber 2),
      S ⊆ {s | R.possible s} → ∀ T k, ¬ Roots.HasLabel S T k := by
  let : IsGalois K (∏ i, f i).SplittingField :=
    IsGalois.of_separable_splitting_field hs
  obtain ⟨R⟩ := model_exists hc hs hd (SplittingField.splits _)
  exact ⟨R,fun _ hh _ _ => R.no_label (hn ∘ (polynomial_split R hs.ne_zero (SplittingField.splits _)).mp) hh _ _⟩

end TwistCompatibility.Genus2.NonSplit
