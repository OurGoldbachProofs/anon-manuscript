import AlgebraicLifting.HStarV7.Special

/-! Order the rays of a stellar subdivision by signed transverse ratio.
The preferred rank preserves the number of negative coordinates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7
open Ehrhart HStar MixedVolume Finset Polynomial
open scoped Classical

namespace Stellar
variable {β : Type} {E : Finset β} {a : β → ℝ}

def below (E : Finset β) (a : β → ℝ) (x : ℝ) : ℕ := #(E.filter fun j => a j < x)

def score (E : Finset β) (a : β → ℝ) (i : β) : ℕ :=
  below E a (a i) + if a i < 0 then 1 else 0

def preferred (E : Finset β) (a : β → ℝ) : ℕ :=
  min (below E a 0) (E.card - 1)

theorem below_mono {x y : ℝ} (h : x ≤ y) : below E a x ≤ below E a y :=
  card_le_card (fun _ h' => mem_filter.mpr ⟨(mem_filter.mp h').1,(mem_filter.mp h').2.trans_le h⟩)

theorem below_lt {i : β} (hi : i ∈ E) : below E a (a i) < E.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  exact (lt_irrefl _ (mem_filter.mp (h hi)).2)

theorem below_strict {i : β} (hi : i ∈ E) {x : ℝ} (hx : a i < x) :
    below E a (a i) < below E a x := by
  apply card_lt_card
  refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hx⟩,fun h => ?_⟩
  exact (lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hi,hx⟩))).2)

theorem below_rank (ha : Set.InjOn a E) (n : ℕ) (hn : n < E.card) :
    ∃ i ∈ E, below E a (a i) = n := by
  let f : E → Fin E.card := fun i => ⟨below E a (a i),below_lt i.property⟩
  have hf : Function.Injective f := by
    intro i j he
    have h : below E a (a i) = below E a (a j) := congrArg Fin.val he
    apply Subtype.ext
    apply ha i.property j.property
    exact le_antisymm
      (le_of_not_gt fun h' => (below_strict j.property h').ne h.symm)
      (le_of_not_gt fun h' => (below_strict i.property h').ne h)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp⟩
  obtain ⟨i,hi⟩ := hb.surjective ⟨n,hn⟩
  exact ⟨i,i.property,congrArg Fin.val hi⟩

theorem preferred_score (ha : Set.InjOn a E) (hne : E.Nonempty) :
    ∃ i ∈ E, below E a (a i) = preferred E a ∧ score E a i = below E a 0 := by
  have hp := card_pos.mpr hne
  obtain ⟨i,hi,he⟩ := below_rank ha (preferred E a) (by unfold preferred; omega)
  refine ⟨i,hi,he,?_⟩
  unfold preferred at he
  unfold score
  split
  · next hn =>
    have := below_strict hi hn
    have hb : below E a 0 ≤ E.card := card_filter_le _ _
    omega
  · next hn =>
    have : below E a 0 ≤ below E a (a i) := below_mono (le_of_not_gt hn)
    omega

theorem extra_score (ha : Set.InjOn a E) {n : ℕ} (hn : 0 < n) (hm : n < E.card) :
    ∃ i ∈ E, below E a (a i) ≠ preferred E a ∧ score E a i = n := by
  by_cases h : n ≤ below E a 0
  · obtain ⟨i,hi,he⟩ := below_rank ha (n-1) (by omega)
    have hb : a i < 0 := by
      by_contra! hh
      have : below E a 0 ≤ below E a (a i) := below_mono hh
      omega
    refine ⟨i,hi,by unfold preferred; omega,?_⟩
    rw [score,ite_eq_left hb]
    omega
  obtain ⟨i,hi,he⟩ := below_rank ha n hm
  have hb : ¬a i < 0 := by
    intro hh
    have := below_strict hi hh
    omega
  refine ⟨i,hi,by unfold preferred; omega,?_⟩
  rw [score,ite_eq_right hb,add_zero,he]

end Stellar

end AlgebraicLifting.HStarV7
