import AlgebraicLifting.HStar.Entries

/-! A squarefree word determines one row, independently of the order of
the slots. Repeated or superfluous letters permit a reduction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStar
open AlgebraicLifting.LogConcave LogConcave.Fan

open Finset MeasureTheory MixedVolume AlgebraicLifting.Convex Filter Topology Function
open scoped Pointwise
variable {d : ℕ} {α : Type}

namespace Cap
variable {v : α → Fin d → ℝ} {o : α} [Fintype α] [DecidableEq α]
variable {B : Cap v o} {q : U d}

variable {I : Finset (Idx d)}

def orderWord (I : Finset (Idx d)) (s : Finset (Option α)) (h : I.card = s.card) :
    Word d α := fun j => if hj : j ∈ I then (equivOfCardEq h ⟨j,hj⟩).val else none

omit [Fintype α] in
theorem order_entry (p : ChamberPolar B.D) (a : Word d α) (s : Finset (Option α))
    (he : I.image a = s) (hc : I.card = s.card) :
    entry p I (atoms a) = entry p I (atoms (orderWord I s hc)) := by
  have hij : Set.InjOn a (I : Set (Idx d)) :=
    card_image_iff.mp ((congrArg Finset.card he).trans hc.symm)
  have hb : Set.BijOn a (I : Set (Idx d)) (s : Set (Option α)) := by
    rw [← he, coe_image]
    exact hij.bijOn_image
  let e : Equiv.Perm I := (equivOfCardEq hc).trans (Set.BijOn.equiv a hb).symm
  let σ : Equiv.Perm (Idx d) := Equiv.Perm.ofSubtype (p := fun j => j ∈ I) e
  funext W
  unfold entry
  rw [← p.perm (I.piecewise (atoms a) W.val) σ]
  congr 1
  funext j
  by_cases hj : j ∈ I
  · have hs : σ j = (e ⟨j,hj⟩).val := Equiv.Perm.ofSubtype_apply_of_mem e hj
    rw [hs, piecewise_eq_of_mem _ _ _ (e ⟨j,hj⟩).property, piecewise_eq_of_mem _ _ _ hj]
    have ha : a (e ⟨j,hj⟩).val = (equivOfCardEq hc ⟨j,hj⟩).val :=
      congrArg Subtype.val ((Set.BijOn.equiv a hb).apply_symm_apply _)
    change atom (a (e ⟨j,hj⟩).val) = atom (orderWord I s hc j)
    delta orderWord
    rw [ha, dite_eq_left hj]
  have hs : σ j = j := Equiv.Perm.ofSubtype_apply_of_not_mem e hj
  simp [hs, piecewise, hj]

omit [Fintype α] in
theorem essential_word {s : Finset (Option α)} {a : Word d α}
    (hs : s ⊆ I.image a) (h : ¬∃ j ∈ I, s ⊆ (I.erase j).image a) :
    I.image a = s ∧ I.card = s.card := by
  have hr (j) (hj : j ∈ I) : a j ∈ s ∧ ∀ k ∈ I, a k = a j → k = j := by
    have hh : ¬s ⊆ (I.erase j).image a := fun f => h ⟨j,hj,f⟩
    obtain ⟨i,hi,hn⟩ := not_subset.mp hh
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (hs hi)
    have he : k = j := by
      by_contra hne
      exact hn (mem_image_of_mem a (mem_erase.mpr ⟨hne,hk⟩))
    subst k
    refine ⟨hi, fun l hl he' => ?_⟩
    by_contra hne
    exact hn (mem_image.mpr ⟨l,mem_erase.mpr ⟨hne,hl⟩,he'⟩)
  have h1 : I.image a = s := Subset.antisymm (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hr j hj).1) hs
  refine ⟨h1, ?_⟩
  rw [← h1, eq_comm, card_image_iff]
  exact fun i hi j hj he => (hr j hj).2 i hi he

def standardRow (p : ChamberPolar B.D) (I : Finset (Idx d)) (q : U d)
    (x : B.layer q I.card) : B.Test → ℝ :=
  entry p I (atoms (orderWord I (B.negative q x) (mem_filter.mp x.property).2.symm))

def rowSpace (p : ChamberPolar B.D) (I : Finset (Idx d)) (q : U d) :=
  Submodule.span ℝ (Set.range (standardRow p I q))

theorem removable (p : ChamberPolar B.D) (a : Word d α) {x : V d} (hx : x ∈ B.roof)
    (hs : B.negative q x ⊆ I.image a) (hn : entry p I (atoms a) ∉ rowSpace p I q) :
    ∃ j ∈ I, B.negative q x ⊆ (I.erase j).image a := by
  by_contra h
  obtain ⟨he,hc⟩ := essential_word hs h
  apply hn
  rw [order_entry p a _ he hc]
  exact Submodule.subset_span (Set.mem_range_self (f := standardRow p I q)
    ⟨x,mem_filter.mpr ⟨hx,hc.symm⟩⟩)

end Cap
end AlgebraicLifting.HStar
