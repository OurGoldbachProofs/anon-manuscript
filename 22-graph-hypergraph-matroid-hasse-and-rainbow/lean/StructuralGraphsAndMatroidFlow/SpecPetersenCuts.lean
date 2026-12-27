module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Matrix SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace Spectral

open Finset

variable {V E I : Type*} [Fintype E] [DecidableEq V]

/-- Each label contributes at each of its two ends. A loop contributes twice. -/
def incidences (s t : E → V) (x : V) :=
  ∑ e, ((if s e = x then 1 else 0) + (if t e = x then 1 else 0) : ℕ)

abbrev crosses (U : Finset V) (x y : V) : Prop :=
  (x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)

def boundary (s t : E → V) (U : Finset V) :=
  ∑ e, if crosses U (s e) (t e) then (1 : ℕ) else 0

def noBridge (s t : E → V) : Prop := ∀ U : Finset V, boundary s t U ≠ 1

lemma countEnds (s t : E → V) (U : Finset V)
    (h : ∀ x, incidences s t x = 3) :
    3 * U.card = ∑ e, ((if s e ∈ U then 1 else 0) +
      (if t e ∈ U then 1 else 0) : ℕ) := by
  have he : 3 * U.card = ∑ x ∈ U, incidences s t x := by simp [h, mul_comm]
  rw [he]
  unfold incidences
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by simp [Finset.sum_add_distrib]

lemma oddBoundary (s t : E → V) (U : Finset V)
    (h : ∀ x, incidences s t x = 3) (hb : noBridge s t) (hu : Odd U.card) :
    3 ≤ boundary s t U := by
  have he : 3 * U.card = boundary s t U +
      2 * ∑ e, if s e ∈ U ∧ t e ∈ U then (1 : ℕ) else 0 := by
    rw [countEnds s t U h, boundary, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold crosses
    by_cases ha : s e ∈ U <;> by_cases hk : t e ∈ U <;> simp [ha, hk]
  have := hb U
  obtain ⟨n, hn⟩ := hu
  omega

lemma oneBlock [Fintype I] (B : I → Finset V)
    (pair : ∀ i j x, x ∈ B i → x ∈ B j → i = j) (x : V) :
    (∑ i, if x ∈ B i then (1 : ℕ) else 0) ≤ 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  exact Finset.card_le_one.mpr fun i hi j hj =>
    pair i j x (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

lemma countBlocks [Fintype I] (s t : E → V) (B : I → Finset V) (U : Finset V)
    (h : ∀ x, incidences s t x = 3) (hb : noBridge s t)
    (ho : ∀ i, Odd (B i).card)
    (pair : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (hout : ∀ i x, x ∈ B i → x ∉ U)
    (sep : ∀ e i, crosses (B i) (s e) (t e) → s e ∈ U ∨ t e ∈ U) :
    Fintype.card I ≤ U.card := by
  have hl : 3 * Fintype.card I ≤ ∑ i, boundary s t (B i) := by
    calc
      _ = ∑ _ : I, (3 : ℕ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => oddBoundary _ _ _ h hb (ho i)
  have hr : (∑ i, boundary s t (B i)) ≤ 3 * U.card := by
    rw [countEnds s t U h]
    unfold boundary
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hs : s e ∈ U
    · have he (i : I) : crosses (B i) (s e) (t e) ↔ t e ∈ B i := by
        have hn : s e ∉ B i := fun hm => hout i _ hm hs
        simp [crosses, hn]
      simp only [he, hs, ↓reduceIte]
      exact (oneBlock B pair (t e)).trans (Nat.le_add_right _ _)
    by_cases ht : t e ∈ U
    · have he (i : I) : crosses (B i) (s e) (t e) ↔ s e ∈ B i := by
        have hn : t e ∉ B i := fun hm => hout i _ hm ht
        simp [crosses, hn]
      simpa only [he, hs, ht, ↓reduceIte, zero_add] using oneBlock B pair (s e)
    have he (i : I) : ¬crosses (B i) (s e) (t e) := fun h' =>
      (sep e i h').elim hs ht
    simp [he]
  omega

variable [Fintype V]

/-- Odd connected components of the vertex deletion give disjoint blocks.
Every edge leaving a block uses a deleted vertex. -/
theorem petersenSupport (s t : E → V) (G : SimpleGraph V)
    (hs : ∀ e, s e ≠ t e → G.Adj (s e) (t e))
    (h : ∀ x, incidences s t x = 3) (hb : noBridge s t) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro S
  let H := (⊤ : G.Subgraph).deleteVerts S
  let I := H.coe.oddComponents
  let B (i : I) := (Subtype.val '' i.val.supp).toFinset
  have ho (i : I) : Odd (B i).card := by
    rw [show (B i).card = i.val.supp.ncard by
      unfold B
      rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]]
    exact i.property
  have pair (i j : I) (x : V) (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
    obtain ⟨a, ha, rfl⟩ := Set.mem_toFinset.mp hi
    obtain ⟨b, hb', he⟩ := Set.mem_toFinset.mp hj
    have hba : b = a := Subtype.ext he
    subst b
    exact Subtype.ext (((i.val.mem_supp_iff _).mp ha).symm.trans
      ((j.val.mem_supp_iff _).mp hb'))
  have hout (i : I) (x : V) (hx : x ∈ B i) : x ∉ S.toFinset := by
    obtain ⟨a, _, rfl⟩ := Set.mem_toFinset.mp hx
    exact fun h' => a.property.2 (Set.mem_toFinset.mp h')
  have step (i : I) {x y : V} (hx : x ∈ B i) (hy : y ∉ B i)
      (ha : x ≠ y → G.Adj x y) : y ∈ S.toFinset := by
    rw [Set.mem_toFinset]
    by_contra hn
    have hadj := ha (fun eq => hy (eq ▸ hx))
    obtain ⟨a, hmem, rfl⟩ := Set.mem_toFinset.mp hx
    let b : H.verts := ⟨y, Set.mem_univ _, hn⟩
    have he : H.coe.Adj a b := by
      rw [Subgraph.coe_adj]
      exact Subgraph.deleteVerts_adj.mpr
        ⟨a.property.1, a.property.2, b.property.1, b.property.2, hadj⟩
    exact hy (Set.mem_toFinset.mpr ⟨b, (i.val.mem_supp_congr_adj he).mp hmem, rfl⟩)
  have hh := countBlocks s t B S.toFinset h hb ho pair hout (by
    intro e i hc
    rcases hc with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact .inr (step i hx hy (hs e))
    · exact .inl (step i hy hx fun hn => (hs e hn.symm).symm))
  apply not_lt.mpr
  change I.ncard ≤ S.ncard
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Set.ncard_eq_toFinset_card']
  exact hh

end Spectral
end StructuralGraphsAndMatroidFlow
