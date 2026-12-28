module

public import HadwigerSevenColoringAndMinorSystems.HscModels
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace HadwigerSevenColoringAndMinorSystems

variable {V : Type} {G : SimpleGraph V} {k : ℕ} {s t : Finset V}

def ProperOn (G : SimpleGraph V) (s : Finset V) (c : V → Fin k) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y

def Paint (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ProperOn G s c

theorem paint_mono (sub : t ⊆ s) (p : Paint G s k) : Paint G t k := by
  obtain ⟨c, hc⟩ := p
  exact ⟨c, fun x hx y hy => hc x (sub hx) y (sub hy)⟩

theorem paint_univ [Fintype V] : Paint G Finset.univ k ↔ G.Colorable k := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk c fun {x y} =>
      hc x (Finset.mem_univ _) y (Finset.mem_univ _)⟩
  · rintro ⟨c⟩
    exact ⟨c, fun _ _ _ _ h => c.valid h⟩

theorem paint_of_induced (pos : 0 < k) (h : (G.induce (s : Set V)).Colorable k) :
    Paint G s k := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨fun x => if hx : x ∈ s then c ⟨x, hx⟩ else ⟨0, pos⟩, ?_⟩
  intro x hx y hy e
  simp only [dite_eq_left hx, dite_eq_left hy]
  exact c.valid (SimpleGraph.induce_adj.mpr e)

variable [DecidableRel G.Adj]

def near (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) : Finset V :=
  s.filter (G.Adj v)

theorem near_mem {v x : V} : x ∈ near G s v ↔ x ∈ s ∧ G.Adj v x :=
  Finset.mem_filter

theorem degree_identity (x : ↥s) :
    (G.induce (s : Set V)).degree x = (near G s x.val).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have eq : (G.induce (s : Set V)).neighborFinset x =
      s.attach.filter (fun v => G.Adj x.val v.val) := by
    ext y
    simp [SimpleGraph.mem_neighborFinset]
  unfold near
  rw [eq]
  simp only [Finset.card_filter]
  exact (Finset.card_filter (fun y : ↥s => G.Adj x.val y.val) s.attach).trans
    (Finset.sum_attach s (fun y => if G.Adj x.val y then 1 else 0))

section
variable [DecidableEq V]

theorem extend_color {v : V} {c : V → Fin k} (hc : ProperOn G (s.erase v) c)
    (lt : ((near G s v).image c).card < k) : Paint G s k := by
  have lt' : ((near G s v).image c).card < (Finset.univ : Finset (Fin k)).card := by
    simpa using lt
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card lt'
  have avoid : ∀ w ∈ s, G.Adj v w → c w ≠ a := by
    intro w hw e eq
    exact ha (Finset.mem_image.mpr ⟨w, near_mem.mpr ⟨hw, e⟩, eq⟩)
  refine ⟨fun x => if x = v then a else c x, ?_⟩
  intro x hx y hy e
  by_cases xv : x = v
  · subst x
    simp only [ite_eq_right e.ne']
    exact (avoid y hy e).symm
  by_cases yv : y = v
  · subst y
    simp only [ite_eq_right xv]
    exact avoid x hx e.symm
  simp only [ite_eq_right xv, ite_eq_right yv]
  exact hc x (Finset.mem_erase.mpr ⟨xv, hx⟩) y (Finset.mem_erase.mpr ⟨yv, hy⟩) e

theorem extend_small_degree {v : V} (h : Paint G (s.erase v) k)
    (lt : (near G s v).card < k) : Paint G s k := by
  obtain ⟨c, hc⟩ := h
  exact extend_color hc (lt_of_le_of_lt Finset.card_image_le lt)

end

def CriticalOn (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  ¬ Paint G s k ∧ ∀ t ⊂ s, Paint G t k

theorem critical_degree (h : CriticalOn G s k) {v : V} (hv : v ∈ s) :
    k ≤ (near G s v).card :=
  by
    classical
    exact le_of_not_gt fun lt => h.1 (extend_small_degree (h.2 _ (Finset.erase_ssubset hv)) lt)

omit [DecidableRel G.Adj] in
theorem minimal_obstruction (h : ¬Paint G s k) :
    ∃ t ⊆ s, CriticalOn G t k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : ∀ t ⊂ s, Paint G t k
    · exact ⟨s, Finset.Subset.refl _, h, small⟩
    push Not at small
    obtain ⟨u, hu, bad⟩ := small
    obtain ⟨r, hr, hcrit⟩ := ih u hu bad
    exact ⟨r, Finset.Subset.trans hr hu.1, hcrit⟩

omit [DecidableRel G.Adj] in
theorem nonempty_critical (hk : 0 < k) (h : CriticalOn G s k) : s.Nonempty := by
  by_contra empty
  exact h.1 ⟨fun _ => ⟨0, hk⟩, fun x hx => (empty ⟨x, hx⟩).elim⟩

def Degenerate (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (d : ℕ) : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∃ v ∈ t, (near G t v).card ≤ d

theorem degenerate_color (h : Degenerate G s k) : Paint G s (k + 1) := by
  by_contra bad
  obtain ⟨t, ht, hc⟩ := minimal_obstruction bad
  obtain ⟨v, hv, low⟩ := h t ht (nonempty_critical (Nat.succ_pos _) hc)
  exact (Nat.not_succ_le_self k) ((critical_degree hc hv).trans low)

theorem critical_seven (h : CriticalOn G s 6) {v : V} (hv : v ∈ s) :
    6 ≤ (near G s v).card := critical_degree h hv

theorem critical_six (h : CriticalOn G s 5) {v : V} (hv : v ∈ s) :
    5 ≤ (near G s v).card := critical_degree h hv

def edgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : ℕ :=
  (G.induce (s : Set V)).edgeFinset.card

theorem handshaking (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    ∑ v ∈ s, (near G s v).card = 2 * edgeCount G s := by
  rw [← Finset.sum_attach s (fun v => (near G s v).card)]
  unfold edgeCount
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun x _ => (degree_identity x).symm

theorem degree_floor (h : ∀ x ∈ s, k ≤ (near G s x).card) :
    s.card * k ≤ 2 * edgeCount G s := by
  rw [← handshaking]
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum h

theorem low_vertex (h : 2 * edgeCount G s < s.card * (k+1)) :
    ∃ x ∈ s, (near G s x).card ≤ k := by
  by_contra hn
  push Not at hn
  exact Nat.not_le_of_lt h (degree_floor hn)

theorem sparse_degenerate (h : ∀ t ⊆ s, t.Nonempty → 2 * edgeCount G t < t.card * (k+1)) :
    Degenerate G s k := fun t ht hn => low_vertex (h t ht hn)

theorem sparse_six (h : ∀ t ⊆ s, t.Nonempty → edgeCount G t < 3 * t.card) :
    Paint G s 6 := by
  apply degenerate_color (k := 5)
  apply sparse_degenerate
  intro t ht hn
  have := h t ht hn
  omega

def MaderSeven : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Excludes H 7 → 7 ≤ Fintype.card W → H.edgeFinset.card + 15 ≤ 5 * Fintype.card W

theorem induced_minor (G : SimpleGraph V) (s : Finset V) : IsMinor (G.induce (s : Set V)) G :=
  subgraph_minor Subtype.val Subtype.val_injective fun e => SimpleGraph.induce_adj.mp e

theorem mader_nine (m : MaderSeven) (h : Excludes G 7) (s : Finset V) :
    Degenerate G s 9 := by
  intro t _ hn
  by_cases small : t.card < 7
  · obtain ⟨x, hx⟩ := hn
    exact ⟨x, hx, (Finset.card_filter_le t (G.Adj x)).trans (by omega)⟩
  have b := m _ (G.induce (t : Set V)) (exclusion_mono h (induced_minor _ _))
  change 7 ≤ Fintype.card ↥t → edgeCount G t + 15 ≤ 5 * Fintype.card ↥t at b
  rw [Fintype.card_coe] at b
  apply low_vertex
  omega

theorem mader_ten [Fintype V] (m : MaderSeven) (h : Excludes G 7) : G.Colorable 10 :=
  paint_univ.mp (degenerate_color (mader_nine m h Finset.univ))

end HadwigerSevenColoringAndMinorSystems
