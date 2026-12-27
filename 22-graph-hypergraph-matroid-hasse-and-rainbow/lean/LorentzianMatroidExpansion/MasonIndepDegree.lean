module
public import LorentzianMatroidExpansion.MasonIndepThreshold
public import Mathlib.Data.Multiset.Replicate

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace LorentzianMatroidExpansion
open Finset

variable {I : Type} [DecidableEq I] [Fintype I]

open scoped Classical in
/-- Parallel classes of nonloops after contracting the selected independent set. -/
def classSet (M : Matroid I) (s : Multiset (Option I)) : Finset (Set I) :=
  (extensions M s).image (extensionClass M s)

/-- Size of the simplification. -/
def simpleSize (M : Matroid I) : ℕ := (classSet M 0).card

theorem classSet_none (M : Matroid I) (s : Multiset (Option I)) :
    classSet M (none ::ₘ s) = classSet M s := by
  have ee : extensions M (none ::ₘ s) = extensions M s := by
    ext i
    rw [mem_extensions, mem_extensions, Multiset.cons_swap, eligible_none]
  have es : selected (none ::ₘ s) = selected s := by
    unfold selected
    rw [Multiset.filterMap_cons_none none _ (f := id) rfl]
  unfold classSet extensionClass
  rw [ee, es]

/-- Contraction by a nonloop loses its own parallel class and can merge others. -/
theorem classSet_contract {M : Matroid I} {s : Multiset (Option I)} {x : I}
    (h : Eligible M (some x ::ₘ s)) :
    (classSet M (some x ::ₘ s)).card + 1 ≤ (classSet M s).card := by
  classical
  let f : Set I → Set I := fun t => M.closure (insert x t)
  let e := extensionClass M s x
  have hx : e ∈ classSet M s := mem_image_of_mem _ (mem_extensions.mpr h)
  have hsub : classSet M (some x ::ₘ s) ⊆ ((classSet M s).erase e).image f := by
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨hi',_,hne⟩ := (eligible_pair i x).mp (mem_extensions.mp hi)
    refine mem_image.mpr ⟨extensionClass M s i, mem_erase.mpr ⟨hne,
      mem_image_of_mem _ (mem_extensions.mpr hi')⟩, ?_⟩
    unfold f extensionClass
    rw [Matroid.closure_insert_closure_eq_closure_insert, selected_some, coe_insert,
      Set.insert_comm]
  have hc := (card_le_card hsub).trans card_image_le
  exact (Nat.add_le_add_right hc 1).trans_eq (card_erase_add_one hx)

theorem classSet_bound {M : Matroid I} {s : Multiset (Option I)} (hs : Eligible M s) :
    (classSet M s).card + s.card ≤ simpleSize M + s.count none := by
  induction s using Multiset.induction_on with
  | empty => simp [simpleSize]
  | cons a s ih =>
    have h := ih hs.tail
    cases a with
    | none =>
      rw [classSet_none, Multiset.card_cons, Multiset.count_cons_self]
      omega
    | some x =>
      have e := classSet_contract hs
      rw [Multiset.card_cons, Multiset.count_cons_of_ne (by simp)]
      omega

theorem classSet_padding (M : Matroid I) (n : ℕ) :
    Eligible M (Multiset.replicate n none) ∧
    classSet M (Multiset.replicate n none) = classSet M 0 := by
  induction n with
  | zero => simp [Eligible, Matroid.empty_indep]
  | succ n ih => rw [Multiset.replicate_succ, eligible_none, classSet_none]; exact ih

/-- Above degree one the exact threshold is the number of nonloop parallel classes. -/
theorem indepTable_degree_iff (M : Matroid I) {d : ℕ} (hd : 2 ≤ d) :
    Lorentzian d (indepTable M) ↔ simpleSize M ≤ d := by
  rw [indepTable_criterion]
  constructor
  · intro h
    obtain ⟨he, hc⟩ := classSet_padding M (d-2)
    have b := h _ (by rw [Multiset.card_replicate]; omega) he
    change (classSet M (Multiset.replicate (d-2) none)).card ≤ _ at b
    rw [hc, Multiset.count_replicate_self, Nat.sub_add_cancel hd] at b
    exact b
  · intro h s hs he
    change (classSet M s).card ≤ _
    have b := classSet_bound he
    omega

theorem free_simpleSize (I : Type) [DecidableEq I] [Fintype I] :
    simpleSize (Matroid.freeOn (Set.univ : Set I)) = Fintype.card I := by
  classical
  let M := Matroid.freeOn (Set.univ : Set I)
  have e : extensions M 0 = univ := by
    ext i
    rw [mem_extensions, eligible_some]
    simp [Eligible, selected, M]
  have hi : Function.Injective (extensionClass M 0) := by
    intro i j h
    simpa [extensionClass, M, selected] using h
  unfold simpleSize classSet
  rw [card_image_of_injective _ hi, e, card_univ]

theorem free_degree_iff (I : Type) [DecidableEq I] [Fintype I] {d : ℕ} (hd : 2 ≤ d) :
    Lorentzian d (indepTable (Matroid.freeOn (Set.univ : Set I))) ↔ Fintype.card I ≤ d := by
  rw [indepTable_degree_iff _ hd, free_simpleSize]

end LorentzianMatroidExpansion
