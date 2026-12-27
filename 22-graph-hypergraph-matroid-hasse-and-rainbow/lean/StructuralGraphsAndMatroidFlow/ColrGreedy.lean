module

public import StructuralGraphsAndMatroidFlow.ColrPair

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace StructuralGraphsAndMatroidFlow
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}

def Painted (G : SimpleGraph V) (S : Finset V) (c : V → Fin d) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

lemma Painted.full {c : V → Fin d} (h : Painted G univ c) : G.Colorable d :=
  ⟨Coloring.mk c fun {u v} => h u (mem_univ _) v (mem_univ _)⟩

variable [DecidableRel G.Adj]

lemma greedy_step {B S : Finset V} {x : V} (hx' : x ∉ B)
    {c : V → Fin d} (hc : Painted G (S.erase x ∪ B) c)
    (hs : ((G.neighborFinset x ∩ (S ∪ B)).image c).card < d) :
    ∃ f : V → Fin d, Painted G (S ∪ B) f ∧ ∀ u ∈ B, f u = c u := by
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
    (show ((G.neighborFinset x ∩ (S ∪ B)).image c).card < (univ : Finset (Fin d)).card
      by simpa using hs)
  have hf : ∀ u ∈ S ∪ B, G.Adj x u → c u ≠ a := fun u hu hxu he =>
    ha (mem_image.mpr ⟨u, mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr hxu, hu⟩, he⟩)
  have ht : ∀ u ∈ S ∪ B, u ≠ x → u ∈ S.erase x ∪ B := by
    intro u hu hne
    exact mem_union.mpr ((mem_union.mp hu).imp_left (fun h => mem_erase.mpr ⟨hne, h⟩))
  refine ⟨fun u => if u = x then a else c u, ?_, fun u hu =>
    by simp [show u ≠ x from fun he => hx' (he ▸ hu)]⟩
  intro u hu v hv huv
  dsimp only
  split_ifs with h1 h2
  · exact (huv.ne (h1.trans h2.symm)).elim
  · subst u
    exact (hf _ hv huv).symm
  · subst v
    exact hf _ hu huv.symm
  exact hc _ (ht _ hu h1) _ (ht _ hv (by assumption)) huv

/-- A connected remainder can be colored toward a vertex with one unit of slack.
The initial set is painted with a single color. -/
theorem greedy_toward (hd : ∀ v, G.degree v ≤ d) (hpos : 0 < d)
    (T B : Finset V) (hdis : Disjoint T B) (hind : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y)
    (slack : ∀ S ⊆ T, S.Nonempty → Shut G T S → ∃ x ∈ S,
      ∀ c : V → Fin d, (∀ u ∈ B, c u = ⟨0, hpos⟩) →
      ((G.neighborFinset x ∩ (S ∪ B)).image c).card < d) :
    ∃ c : V → Fin d, Painted G (T ∪ B) c := by
  suffices ∀ S ⊆ T, ∃ c : V → Fin d, Painted G (S ∪ B) c ∧ ∀ u ∈ B, c u = ⟨0, hpos⟩ by
    obtain ⟨c, hc, _⟩ := this T Subset.rfl
    exact ⟨c, hc⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs
    rcases S.eq_empty_or_nonempty with rfl | hn
    · refine ⟨fun _ => ⟨0, hpos⟩, ?_, fun _ _ => rfl⟩
      rw [empty_union]
      exact fun _ hx _ hy hxy => (hind _ hx _ hy hxy).elim
    have hex : ∃ x ∈ S, ∀ c : V → Fin d, (∀ u ∈ B, c u = ⟨0, hpos⟩) →
        ((G.neighborFinset x ∩ (S ∪ B)).image c).card < d := by
      by_cases h : Shut G T S
      · exact slack S hs hn h
      unfold Shut at h
      push Not at h
      obtain ⟨x, hx, y, hy, hxy, hy'⟩ := h
      refine ⟨x, hx, fun _ _ => card_image_le.trans_lt ((card_lt_card ?_).trans_le (hd x))⟩
      exact ⟨inter_subset_left, fun hh => (mem_union.mp (mem_inter.mp
        (hh ((G.mem_neighborFinset ..).mpr hxy))).2).elim hy' (disjoint_left.mp hdis hy)⟩
    obtain ⟨x, hx, hm⟩ := hex
    obtain ⟨c, hc, hc'⟩ := ih _ (erase_ssubset hx) ((erase_subset ..).trans hs)
    obtain ⟨f, hf, hf'⟩ := greedy_step (disjoint_left.mp hdis (hs hx)) hc (hm c hc')
    exact ⟨f, hf, fun u hu => (hf' u hu).trans (hc' u hu)⟩

theorem greedy_proper (h : G.Connected) (hd : ∀ v, G.degree v ≤ d) (hpos : 0 < d)
    (T : Finset V) (ht : T ≠ univ) : ∃ c : V → Fin d, Painted G T c := by
  have hh := greedy_toward hd hpos T ∅ (by simp) (by simp) (by
    intro S hs hn _
    by_cases h' : Shut G univ S
    · exact (ht (Subset.antisymm (subset_univ _) ((solid_univ h S (subset_univ _) hn h').symm ▸
        hs))).elim
    unfold Shut at h'
    push Not at h'
    obtain ⟨x, hx, y, _, hxy, hy⟩ := h'
    refine ⟨x, hx, fun _ _ => card_image_le.trans_lt ((card_lt_card ?_).trans_le (hd x))⟩
    rw [union_empty]
    exact ⟨inter_subset_left, fun hh =>
      hy (mem_inter.mp (hh ((G.mem_neighborFinset ..).mpr hxy))).2⟩)
  simpa using hh

theorem greedy_cut (h : G.Connected) (hd : ∀ v, G.degree v ≤ d) (hpos : 0 < d)
    (v : V) (ht : ¬Solid G (univ.erase v)) : G.Colorable d := by
  obtain ⟨A, hA, hn, hc, hn'⟩ := split_of_not_solid ht
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hn'
  obtain ⟨f, hf⟩ := greedy_proper h hd hpos (insert v A) (by
    intro he
    have h' : b ∈ insert v A := he.symm ▸ mem_univ _
    exact (mem_insert.mp h').elim (mem_erase.mp (mem_sdiff.mp hb).1).1 (mem_sdiff.mp hb).2)
  obtain ⟨g, hg⟩ := greedy_proper h hd hpos (univ \ A) (by
    intro he
    have h' : a ∈ univ \ A := he.symm ▸ mem_univ _
    exact (mem_sdiff.mp h').2 ha)
  let c := fun x => if x ∈ A then f x else Equiv.swap (g v) (f v) (g x)
  have heq : ∀ x ∈ insert v A, c x = f x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [c]
    simp [c, hx]
  have hs : ∀ x ∈ A, ∀ y, G.Adj x y → c x ≠ c y := by
    intro x hx y hxy
    have hx' : x ∈ insert v A := mem_insert_of_mem hx
    have hy' : y ∈ insert v A := mem_insert.mpr (or_iff_not_imp_left.mpr
      (fun h' => hc _ hx y (mem_erase.mpr ⟨h', mem_univ _⟩) hxy))
    rw [heq x hx', heq y hy']
    exact hf _ hx' _ hy' hxy
  apply Painted.full (c := c)
  intro x _ y _ hxy
  by_cases hx : x ∈ A
  · exact hs _ hx _ hxy
  by_cases hy : y ∈ A
  · exact (hs _ hy _ hxy.symm).symm
  simp only [c, ite_eq_right hx, ite_eq_right hy]
  exact (Equiv.swap _ _).injective.ne (hg _ (mem_sdiff.mpr ⟨mem_univ _, hx⟩)
    _ (mem_sdiff.mpr ⟨mem_univ _, hy⟩) hxy)

end StructuralGraphsAndMatroidFlow
