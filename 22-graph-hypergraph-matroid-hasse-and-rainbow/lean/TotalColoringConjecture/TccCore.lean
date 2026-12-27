import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TotalColoringConjecture

variable {V : Type*} {G H : SimpleGraph V} {k l : ℕ}

structure Proper (G : SimpleGraph V) (v : V → ℕ) (e : V → V → ℕ) : Prop where
  sym : ∀ {x y}, G.Adj x y → e x y = e y x
  vert : ∀ {x y}, G.Adj x y → v x ≠ v y
  inc : ∀ {x y}, G.Adj x y → v x ≠ e x y
  inj : ∀ {x y z}, G.Adj x y → G.Adj x z → e x y = e x z → y = z

structure Valid (G : SimpleGraph V) (k : ℕ) (v : V → ℕ) (e : V → V → ℕ)
    : Prop extends Proper G v e where
  vb : ∀ x, v x < k
  eb : ∀ {x y}, G.Adj x y → e x y < k

def Total (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ v e, Valid G k v e

def Exact (G : SimpleGraph V) (k : ℕ) : Prop :=
  Total G k ∧ ∀ l, Total G l → k ≤ l

theorem Total.mono (h : Total G k) (b : k ≤ l) : Total G l := by
  obtain ⟨v,e,t⟩ := h
  exact ⟨v,e,t.toProper, fun x => (t.vb x).trans_le b, fun a => (t.eb a).trans_le b⟩

theorem Total.subgraph (h : Total G k) (a : H ≤ G) : Total H k := by
  obtain ⟨v,e,t⟩ := h
  exact ⟨v,e,⟨fun q => t.sym (a q), fun q => t.vert (a q), fun q => t.inc (a q),
    fun q r => t.inj (a q) (a r)⟩, t.vb, fun q => t.eb (a q)⟩

theorem Total.pull {W : Type*} {F : SimpleGraph W} (h : Total G k)
    (f : W → V) (hf : Function.Injective f) (a : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y)) :
    Total F k := by
  obtain ⟨v,e,t⟩ := h
  exact ⟨fun x => v (f x), fun x y => e (f x) (f y),
    ⟨fun q => t.sym (a q), fun q => t.vert (a q), fun q => t.inc (a q),
    fun q r s => hf (t.inj (a q) (a r) s)⟩, fun x => t.vb _, fun q => t.eb (a q)⟩

theorem chooseOutside (s t : Finset ℕ) (h : t.card < s.card) :
    ∃ a ∈ s, a ∉ t := by
  by_contra! q
  exact (not_le_of_gt h) (Finset.card_le_card q)

variable [Fintype V] [DecidableRel G.Adj] {v : V → ℕ} {e : V → V → ℕ}

def colorsAt (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℕ) (e : V → V → ℕ)
    (x : V) := insert (v x) ((G.neighborFinset x).image (e x))

theorem Proper.count (t : Proper G v e) (x : V) :
    (colorsAt G v e x).card = G.degree x + 1 := by
  have a : v x ∉ (G.neighborFinset x).image (e x) := by
    intro h
    obtain ⟨y,b,c⟩ := Finset.mem_image.mp h
    exact t.inc ((G.mem_neighborFinset _ _).mp b) c.symm
  rw [colorsAt, Finset.card_insert_of_notMem a, Finset.card_image_of_injOn]
  · rfl
  intro y hy z hz
  exact t.inj ((G.mem_neighborFinset _ _).mp hy) ((G.mem_neighborFinset _ _).mp hz)

theorem Valid.subset (t : Valid G k v e) (x : V) :
    colorsAt G v e x ⊆ Finset.range k := by
  intro a h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Finset.mem_range.mpr (t.vb _)
  obtain ⟨y,b,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_range.mpr (t.eb ((G.mem_neighborFinset _ _).mp b))

theorem Valid.full (t : Valid G k v e) {x : V} (hd : G.degree x + 1 = k)
    {a : ℕ} (ha : a < k) (hne : v x ≠ a) : ∃ y, G.Adj x y ∧ e x y = a := by
  have q := Finset.eq_of_subset_of_card_le (t.subset x)
    (by rw [Finset.card_range, t.count, hd])
  have h : a ∈ colorsAt G v e x := q.symm ▸ Finset.mem_range.mpr ha
  obtain ⟨y,b,c⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp h).resolve_left (Ne.symm hne))
  exact ⟨y,(G.mem_neighborFinset _ _).mp b,c⟩

theorem Total.star (t : Total G k) (x : V) : G.degree x + 1 ≤ k := by
  obtain ⟨v,e,h⟩ := t
  simpa only [h.count, Finset.card_range] using Finset.card_le_card (h.subset x)

theorem Total.lower [Nonempty V] (t : Total G k) : G.maxDegree + 1 ≤ k := by
  obtain ⟨x,h⟩ := G.exists_maximal_degree_vertex
  rw [h]
  exact t.star x

theorem exactNext [Nonempty V] (u : Total G (G.maxDegree+2))
    (h : ¬ Total G (G.maxDegree+1)) : Exact G (G.maxDegree+2) := by
  refine ⟨u, fun l t => ?_⟩
  have : ¬ l ≤ G.maxDegree+1 := fun b => h (t.mono b)
  omega

end TotalColoringConjecture
