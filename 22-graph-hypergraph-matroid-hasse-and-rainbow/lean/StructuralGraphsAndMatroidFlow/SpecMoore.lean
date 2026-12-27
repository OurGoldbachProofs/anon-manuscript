module

public import StructuralGraphsAndMatroidFlow.SpecArithmetic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

variable {V : Type*} {G : SimpleGraph V}

lemma noTriangle (hg : G.girth = 5) {x y z : V}
    (ha : G.Adj x y) (hb : G.Adj x z) (hc : G.Adj y z) : False := by
  let w : G.Walk x x := .cons ha (.cons hc (.cons hb.symm .nil))
  have h : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [w, Walk.isPath_def, ha.ne', hb.ne', hc.ne]
  have := h.girth_le_length
  simp [w, hg] at this

lemma noSquare (hg : G.girth = 5) {x y u v : V} (hne : x ≠ y)
    (hu : u ∈ G.commonNeighbors x y) (hv : v ∈ G.commonNeighbors x y) : u = v := by
  obtain ⟨a, b⟩ := (show G.Adj x u ∧ G.Adj y u from hu)
  obtain ⟨c, d⟩ := (show G.Adj x v ∧ G.Adj y v from hv)
  by_contra e
  let w : G.Walk x x := .cons a (.cons b.symm (.cons d (.cons c.symm .nil)))
  have h : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [w, Walk.isPath_def, a.ne', b.ne', c.ne', d.ne, e, hne.symm]
  have := h.girth_le_length
  simp [w, hg] at this

lemma commonOfTwo (hd : G.diam = 2) {x y : V} (hne : x ≠ y)
    (ha : ¬ G.Adj x y) : (G.commonNeighbors x y).Nonempty := by
  apply Set.nonempty_iff_ne_empty.mpr
  intro h
  have he : G.ediam = 2 := by
    rw [← natCast_diam_eq_ediam_iff.mpr (ediam_ne_top_of_diam_ne_zero (by omega : G.diam ≠ 0)), hd]
    rfl
  exact (not_lt.mpr (edist_le_ediam.trans he.le)) (two_lt_edist_iff.mpr ⟨hne, ha, h⟩)

variable [Fintype V] [DecidableRel G.Adj]

lemma degreeTwoOfDiameter {d : ℕ} (h : G.IsRegularOfDegree d)
    (hd : G.diam = 2) : 2 ≤ d := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp fun e =>
    (show G.diam ≠ 0 by omega) (diam_eq_zero.mpr (.inr e))
  have ht : ¬ G = ⊤ := fun e => (show G.diam ≠ 1 by omega) (diam_eq_one.mpr e)
  have hn : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! hn
    apply ht
    ext x y
    exact ⟨Adj.ne, hn x y⟩
  obtain ⟨x, y, he, ha⟩ := hn
  obtain ⟨z, hz⟩ := commonOfTwo hd he ha
  obtain ⟨a, b⟩ := (show G.Adj x z ∧ G.Adj y z from hz)
  rw [← h z, ← G.card_neighborFinset_eq_degree]
  classical
  have hs : ({x, y} : Finset V) ⊆ G.neighborFinset z := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(G.mem_neighborFinset _ _).mpr a.symm, (G.mem_neighborFinset _ _).mpr b.symm⟩
  simpa [he] using Finset.card_le_card hs

lemma mooreStrong {d : ℕ} (h : G.IsRegularOfDegree d)
    (hd : G.diam = 2) (hg : G.girth = 5) :
    G.IsSRGWith (Fintype.card V) d 0 1 := by
  refine ⟨rfl, h, ?_, ?_⟩
  · intro x y ha
    exact Fintype.card_eq_zero_iff.mpr ⟨fun z => noTriangle hg ha z.2.1 z.2.2⟩
  · intro x y he ha
    obtain ⟨z, hz⟩ := commonOfTwo hd he ha
    exact Fintype.card_eq_one_iff.mpr ⟨⟨z, hz⟩, fun w =>
      Subtype.ext (noSquare hg he w.2 hz)⟩

theorem smallDegreeBoundary {d : ℕ} (h : G.IsRegularOfDegree d) (hl : d ≤ 1) :
    G.diam ≠ 2 := by
  intro hd
  have := degreeTwoOfDiameter h hd
  omega

theorem hoffmanSingleton {d : ℕ} (h : G.IsRegularOfDegree d)
    (hd : G.diam = 2) (hg : G.girth = 5) :
    Fintype.card V = d^2 + 1 ∧ (d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57) := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp fun e =>
    (show G.diam ≠ 0 by omega) (diam_eq_zero.mpr (.inr e))
  have hl := degreeTwoOfDiameter h hd
  obtain ⟨hc, z, hz⟩ := mooreParameters hl (mooreStrong h hd hg)
  exact ⟨hc, mooreFilter d hl z hz⟩

open Polynomial in
theorem mooreSpectrum [DecidableEq V] {d : ℕ} (h : G.IsRegularOfDegree d)
    (hd : G.diam = 2) (hg : G.girth = 5) :
    let s := Real.sqrt (4 * (d : ℝ) - 3)
    ∃ m k : ℕ, m + k = d^2 ∧
      (G.adjMatrix ℝ).charpoly = (X - C (d : ℝ)) *
        (X - C ((s - 1) / 2)) ^ m * (X - C ((-s - 1) / 2)) ^ k ∧
      ((m : ℝ) - k) * s = (d : ℝ)^2 - 2 * d ∧
      (d = 2 ∨ ∃ r : ℕ, s = r ∧ Odd r ∧ r ∣ 15) := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp fun e =>
    (show G.diam ≠ 0 by omega) (diam_eq_zero.mpr (.inr e))
  have hl := degreeTwoOfDiameter h hd
  have hs := mooreStrong h hd hg
  obtain ⟨hc, z, hz⟩ := mooreParameters hl hs
  let s := Real.sqrt (4 * (d : ℝ) - 3)
  have hreal : (2 : ℝ) ≤ d := by exact_mod_cast hl
  have hsq : s ^ 2 = 4 * (d : ℝ) - 3 := Real.sq_sqrt (by linarith)
  obtain ⟨m, k, hv, hp, he⟩ :=
    adjacencyCharpoly hs (s := s) (t := 1) (by simp) (by rw [hsq]; ring)
  rw [hc] at hv he
  refine ⟨m, k, by omega, hp, ?_, ?_⟩
  · simpa using he
  by_cases h2 : d = 2
  · exact .inl h2
  obtain ⟨r, hr, hr', he'⟩ := mooreDivisor d (by omega) z hz
  refine .inr ⟨r, ?_, hr, hr'⟩
  have hrq : (r : ℝ)^2 + 3 = 4 * (d : ℝ) := by exact_mod_cast he'
  rw [show 4 * (d : ℝ) - 3 = (r : ℝ)^2 by linarith, Real.sqrt_sq (by positivity)]

end Spectral
end StructuralGraphsAndMatroidFlow
