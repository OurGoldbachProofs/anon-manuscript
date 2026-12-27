module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

open Set SimpleGraph
namespace StructuralGraphsAndMatroidFlow
namespace TutteBerge
variable {V W : Type*} {G : SimpleGraph V} {d : ℕ}

noncomputable def oddAfter (G : SimpleGraph V) (S : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard

theorem tutteOneFactor [Finite V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ∀ S, oddAfter G S ≤ S.ncard := by
  simp only [tutte, IsTutteViolator, not_lt, oddAfter]

lemma oddIso {H : SimpleGraph W} (φ : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  have h (c : G.ConnectedComponent) :
      φ.connectedComponentEquiv c ∈ H.oddComponents ↔ c ∈ G.oddComponents := by
    have h' := Nat.card_congr (ConnectedComponent.isoEquivSupp φ c)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h'
    change Odd (φ.connectedComponentEquiv c).supp.ncard ↔ Odd c.supp.ncard
    rw [h']
  refine ncard_congr (fun c _ => φ.connectedComponentEquiv c) (fun c => (h c).mpr)
    (fun _ _ _ _ h => φ.connectedComponentEquiv.injective h) ?_
  intro b hb
  obtain ⟨c, rfl⟩ := φ.connectedComponentEquiv.surjective b
  exact ⟨c, (h c).mp hb, rfl⟩

/-- Adjoin d mutually adjacent universal vertices. -/
def pad (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => u ≠ v
    | _, _ => True
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => Ne.symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr _ => fun h => h rfl

def paddedSet (S : Set V) (d : ℕ) : Set (V ⊕ Fin d) :=
  (Sum.inl '' S) ∪ range Sum.inr

lemma inlPadded (S : Set V) (v : V) (d : ℕ) :
    Sum.inl v ∈ paddedSet S d ↔ v ∈ S := by simp [paddedSet]

lemma inrPadded (S : Set V) (v : Fin d) : Sum.inr v ∈ paddedSet S d :=
  Or.inr ⟨v, rfl⟩

lemma oddPadded (G : SimpleGraph V) (S : Set V) (d : ℕ) :
    oddAfter (pad G d) (paddedSet S d) = oddAfter G S := by
  let H := (⊤ : G.Subgraph).deleteVerts S
  let K := (⊤ : (pad G d).Subgraph).deleteVerts (paddedSet S d)
  let f : H.verts → K.verts := fun u =>
    ⟨Sum.inl u.val, trivial, fun h => u.prop.2 ((inlPadded S _ d).mp h)⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
    rintro ⟨v | i, hv⟩
    · exact ⟨⟨v, trivial, fun h => hv.2 ((inlPadded S _ d).mpr h)⟩, rfl⟩
    exact (hv.2 (inrPadded S i)).elim
  symm
  apply oddIso (G := H.coe) (H := K.coe)
    (φ := ⟨Equiv.ofBijective f hf, ?_⟩)
  intro x y
  change (K.Adj (f x).val (f y).val ↔ H.Adj x.val y.val)
  exact ⟨fun h => ⟨x.prop, y.prop, h.2.2⟩,
    fun h => ⟨(f x).prop, (f y).prop, h.2.2⟩⟩

lemma remainUniversal (G : SimpleGraph V) (T : Set (V ⊕ Fin d)) {i : Fin d}
    (hi : Sum.inr i ∉ T) :
    ((⊤ : (pad G d).Subgraph).deleteVerts T).coe.Preconnected := by
  let K := (⊤ : (pad G d).Subgraph).deleteVerts T
  let v : K.verts := ⟨Sum.inr i, trivial, hi⟩
  have h (x : K.verts) : K.coe.Reachable x v := by
    by_cases he : x = v
    · rw [he]
    apply Adj.reachable
    change K.Adj x.val v.val
    refine ⟨x.prop, v.prop, ?_⟩
    rcases x with ⟨x | j, hx⟩
    · exact True.intro
    exact fun hj => he (Subtype.ext (congrArg Sum.inr hj))
  exact fun x y => (h x).trans (h y).symm

variable [Finite V]

lemma sizePadded (S : Set V) (d : ℕ) : (paddedSet S d).ncard = S.ncard + d := by
  have hd : Disjoint ((Sum.inl : V → V ⊕ Fin d) '' S) (range Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, _, rfl⟩ ⟨i, h⟩
    cases h
  rw [paddedSet, ncard_union_eq hd, ncard_image_of_injective _ Sum.inl_injective,
    ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

lemma oddParity (G : SimpleGraph V) (S : Set V) :
    Odd (oddAfter G S) ↔ Odd Sᶜ.ncard := by
  rw [oddAfter, odd_ncard_oddComponents, Nat.card_coe_set_eq, Subgraph.deleteVerts_verts,
    Subgraph.verts_top, compl_eq_univ_sdiff]

lemma oddBound [Finite W] {H : SimpleGraph W} (h : H.Preconnected) :
    H.oddComponents.ncard ≤ 1 := by
  let _ := h.subsingleton_connectedComponent
  exact ncard_le_one_iff_subsingleton.mpr fun _ _ _ _ => Subsingleton.elim _ _

theorem perfectPad (G : SimpleGraph V) (d : ℕ) (he : Even (Nat.card V + d)) :
    (∃ M : (pad G d).Subgraph, M.IsPerfectMatching) ↔
      ∀ S, oddAfter G S ≤ S.ncard + d := by
  rw [tutteOneFactor]
  constructor
  · intro h S
    simpa only [sizePadded, oddPadded] using h (paddedSet S d)
  intro h T
  by_cases hT : ∀ i : Fin d, Sum.inr i ∈ T
  · have heq : T = paddedSet (Sum.inl ⁻¹' T) d := by
      ext (v | i)
      · rw [inlPadded]; rfl
      · exact iff_of_true (hT i) (inrPadded _ _)
    rw [heq, sizePadded, oddPadded]
    exact h _
  push Not at hT
  obtain ⟨i, hi⟩ := hT
  have h1 : oddAfter (pad G d) T ≤ 1 := oddBound (remainUniversal G T hi)
  by_cases h0 : T.ncard = 0
  · have hp := oddParity (pad G d) T
    have hc := ncard_compl_add_ncard T
    rw [Nat.card_sum, Nat.card_fin] at hc
    rw [Nat.odd_iff, Nat.odd_iff] at hp
    rw [Nat.even_iff] at he
    omega
  omega

end TutteBerge
end StructuralGraphsAndMatroidFlow

