module

public import StructuralGraphsAndMatroidFlow.SpecPetersen

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

open Finset

variable {V E : Type*}

/-- Delete exactly one edge label and keep every other parallel copy. -/
def withoutLabel (p q : E → V) (e : E) : SimpleGraph V :=
  fromEdgeSet (Set.range fun f : {f : E // f ≠ e} => s(p f, q f))

lemma remainingAdj (p q : E → V) {e f : E} (he : f ≠ e) (hne : p f ≠ q f) :
    (withoutLabel p q e).Adj (p f) (q f) :=
  ⟨⟨⟨f, he⟩, rfl⟩, hne⟩

lemma staysOnSide [DecidableEq V] (p q : E → V) (U : Finset V) (e : E)
    (h : ∀ f, crosses U (p f) (q f) → f = e) {x y : V}
    (hw : (withoutLabel p q e).Reachable x y) (hx : x ∈ U) : y ∈ U := by
  refine closeWalk (U : Set V) ?_ hw.some hx
  intro i j ha hi
  by_contra hj
  change i ∈ U at hi
  change j ∉ U at hj
  obtain ⟨⟨⟨f, hf⟩, eq⟩, -⟩ := ha
  apply hf
  apply h
  rcases Sym2.eq_iff.mp eq with h' | h' <;> simp [crosses, h'.1, h'.2, hi, hj]

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The cut definition of bridgelessness agrees with connectivity
of every pair of endpoints after deleting its own label. -/
theorem noBridge_iff (p q : E → V) :
    noBridge p q ↔ ∀ e, (withoutLabel p q e).Reachable (p e) (q e) := by
  classical
  constructor
  · intro h e
    by_contra hn
    let U := {x : V | (withoutLabel p q e).Reachable (p e) x}.toFinset
    apply h U
    rw [boundary, Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcross
      by_contra hf
      have hne : p f ≠ q f := by
        intro eq
        simp [crosses, eq] at hcross
      have hr := (remainingAdj p q hf hne).reachable
      simp only [crosses, U, Set.mem_toFinset, Set.mem_ofPred] at hcross
      rcases hcross with h' | h'
      · exact h'.2 (h'.1.trans hr)
      · exact h'.2 (h'.1.trans hr.symm)
    · rintro rfl
      left
      simp only [U, Set.mem_toFinset, Set.mem_ofPred]
      exact ⟨Reachable.rfl, hn⟩
  · intro hr U hu
    rw [boundary, Finset.sum_boole, Nat.cast_id] at hu
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hu
    have hm : e ∈ Finset.univ.filter (fun f => crosses U (p f) (q f)) := by rw [he]; simp
    have heq (f) (hf : crosses U (p f) (q f)) : f = e := by
      apply Finset.mem_singleton.mp
      rw [← he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    rcases (Finset.mem_filter.mp hm).2 with h | h
    · exact h.2 (staysOnSide p q U e heq (hr e) h.1)
    · exact h.2 (staysOnSide p q U e heq (hr e).symm h.1)

theorem petersenDeletion (p q : E → V) (h : ∀ x, incidences p q x = 3)
    (hb : ∀ e, (withoutLabel p q e).Reachable (p e) (q e)) :
    ∃ L, edgeFactor p q L :=
  petersenMultigraph p q h ((noBridge_iff p q).mpr hb)

omit [Fintype V] in
/-- A cubic multigraph with a loop would have a one-edge cut. -/
theorem cubicLoopless (p q : E → V) (h : ∀ x, incidences p q x = 3)
    (hb : noBridge p q) (e : E) : p e ≠ q e := by
  classical
  intro he
  have hl := oddBoundary p q {p e} h hb (by simp)
  have hsum := countEnds p q {p e} h
  simp only [Finset.card_singleton, mul_one, Finset.mem_singleton] at hsum
  let a (f : E) := if crosses {p e} (p f) (q f) then (1 : ℕ) else 0
  let b (f : E) := ((if p f = p e then 1 else 0) + (if q f = p e then 1 else 0) : ℕ)
  have hlt : (∑ f, a f) < ∑ f, b f := by
    apply Finset.sum_lt_sum
    · intro f _
      simp only [a, b, crosses, Finset.mem_singleton]
      grind
    · exact ⟨e, Finset.mem_univ _, by simp [a, b, crosses, he]⟩
  exact (not_lt_of_ge hl) (hlt.trans_eq hsum.symm)

end Spectral
end StructuralGraphsAndMatroidFlow
