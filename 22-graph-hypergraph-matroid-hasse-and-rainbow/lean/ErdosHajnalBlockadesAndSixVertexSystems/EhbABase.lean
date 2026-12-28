import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V W : Type}

/-- There is no vertex injection preserving edges and nonedges. -/
def InducedFree (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  ¬ Nonempty (SimpleGraph.Embedding H G)

/-- A clique in either of the two colours. -/
def Homogeneous (G : SimpleGraph V) (s : Finset V) : Prop :=
  (s : Set V).Pairwise G.Adj ∨ (s : Set V).Pairwise (Gᶜ).Adj

/-- The exponent is positive and the bound applies to every order, with unit constant. -/
def HasEHWith (H : SimpleGraph U) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), InducedFree H G →
    ∃ s : Finset (Fin n), Homogeneous G s ∧ (n : ℝ) ^ c ≤ s.card

def HasEH (H : SimpleGraph U) : Prop :=
  ∃ c : ℝ, HasEHWith H c

/-- The homogeneous number in terms of the two extremal cardinalities. -/
noncomputable def homNum (G : SimpleGraph V) : ℕ :=
  max G.cliqueNum Gᶜ.cliqueNum

variable {H : SimpleGraph U} {G : SimpleGraph V} {J : SimpleGraph W}
  {s : Finset V} {c : ℝ}

theorem inducedFree_restrict (hf : InducedFree H G) (e : SimpleGraph.Embedding J G) :
    InducedFree H J :=
  fun ⟨f⟩ => hf ⟨f.trans e⟩

theorem inducedFree_enlarge (hf : InducedFree H G) (e : SimpleGraph.Embedding H J) :
    InducedFree J G :=
  fun ⟨f⟩ => hf ⟨e.trans f⟩

theorem inducedFree_compl : InducedFree Hᶜ Gᶜ ↔ InducedFree H G :=
  ⟨fun h ⟨e⟩ => h ⟨SimpleGraph.Embedding.complEquiv e⟩,
   fun h ⟨e⟩ => h ⟨SimpleGraph.Embedding.complEquiv.symm e⟩⟩

theorem homogeneous_compl : Homogeneous Gᶜ s ↔ Homogeneous G s := by
  rw [Homogeneous, compl_compl, or_comm, Homogeneous]

theorem clique_map (e : SimpleGraph.Embedding G J) (hs : G.IsClique s) :
    J.IsClique (s.map e.toEmbedding) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_rel_iff.mpr (hs hu hv (fun h => hxy (congrArg _ h)))

theorem homogeneous_map (e : SimpleGraph.Embedding G J) (hs : Homogeneous G s) :
    Homogeneous J (s.map e.toEmbedding) := by
  rcases hs with h | h
  · exact Or.inl (clique_map e h)
  · exact Or.inr (clique_map (SimpleGraph.Embedding.complEquiv e) h)

theorem homNum_eq (G : SimpleGraph V) :
    homNum G = max G.cliqueNum G.indepNum := by
  rw [homNum, SimpleGraph.cliqueNum_compl]

theorem homNum_compl (G : SimpleGraph V) : homNum Gᶜ = homNum G := by
  rw [homNum, compl_compl, max_comm, homNum]

theorem homogeneous_bound [Finite V] (hs : Homogeneous G s) :
    s.card ≤ homNum G := by
  rcases hs with h | h
  · exact le_max_of_le_left (SimpleGraph.IsClique.card_le_cliqueNum h)
  · exact le_max_of_le_right (SimpleGraph.IsClique.card_le_cliqueNum h)

theorem homNum_attained (G : SimpleGraph V) :
    ∃ s : Finset V, Homogeneous G s ∧ s.card = homNum G := by
  rcases le_total G.cliqueNum Gᶜ.cliqueNum with h | h
  · obtain ⟨t, ht⟩ := Gᶜ.exists_isNClique_cliqueNum
    exact ⟨t, Or.inr ht.isClique, ht.card_eq.trans (max_eq_right h).symm⟩
  · obtain ⟨t, ht⟩ := G.exists_isNClique_cliqueNum
    exact ⟨t, Or.inl ht.isClique, ht.card_eq.trans (max_eq_left h).symm⟩

theorem homNum_mono [Finite W] (e : SimpleGraph.Embedding G J) :
    homNum G ≤ homNum J := by
  obtain ⟨t, ht, h⟩ := homNum_attained G
  simpa only [Finset.card_map, h] using homogeneous_bound (homogeneous_map e ht)

theorem ehWith_finite (h : HasEHWith H c) (G : SimpleGraph V) [Fintype V]
    (hf : InducedFree H G) :
    ∃ s : Finset V, Homogeneous G s ∧ (Fintype.card V : ℝ) ^ c ≤ s.card := by
  let e := SimpleGraph.Embedding.comap (Fintype.equivFin V).symm.toEmbedding G
  obtain ⟨t, ht, hcard⟩ := h.2 _ _ (inducedFree_restrict hf e)
  exact ⟨_, homogeneous_map e ht, by rwa [Finset.card_map]⟩

theorem ehWith_compl_forward (h : HasEHWith H c) : HasEHWith Hᶜ c := by
  refine ⟨h.1, fun n G hf => ?_⟩
  have hfree : InducedFree H Gᶜ := inducedFree_compl.mp (by rwa [compl_compl])
  obtain ⟨s, hs, hn⟩ := h.2 n Gᶜ hfree
  exact ⟨s, homogeneous_compl.mp hs, hn⟩

theorem ehWith_compl : HasEHWith Hᶜ c ↔ HasEHWith H c :=
  ⟨fun h => by simpa only [compl_compl] using ehWith_compl_forward h, ehWith_compl_forward⟩

theorem eh_compl : HasEH Hᶜ ↔ HasEH H :=
  exists_congr (fun _ => ehWith_compl)

theorem ehWith_mono (e : SimpleGraph.Embedding H J) (h : HasEHWith J c) : HasEHWith H c :=
  ⟨h.1, fun n G hf => h.2 n G (inducedFree_enlarge hf e)⟩

theorem eh_mono (e : SimpleGraph.Embedding H J) (h : HasEH J) : HasEH H :=
  h.imp (fun _ => ehWith_mono e)

end Ehb
