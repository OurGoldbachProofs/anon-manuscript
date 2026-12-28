import ErdosHajnalBlockadesAndSixVertexSystems.EhbABase
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCModules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V W : Type} {H : SimpleGraph U} {G : SimpleGraph V} {J : SimpleGraph W}

/-- The lexicographic product substitutes `J` at every vertex of `G`. -/
def lexGraph (G : SimpleGraph V) (J : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∨ x.1 = y.1 ∧ J.Adj x.2 y.2
  symm.symm _ _ h := h.elim (fun a => Or.inl a.symm) (fun b => Or.inr ⟨b.1.symm, b.2.symm⟩)
  loopless.irrefl x h := h.elim (G.loopless.irrefl x.1) (fun b => J.loopless.irrefl x.2 b.2)

theorem lex_compl (G : SimpleGraph V) (J : SimpleGraph W) :
    (lexGraph G J)ᶜ = lexGraph Gᶜ Jᶜ := by
  ext ⟨x, y⟩ ⟨z, w⟩
  by_cases h : x = z
  · subst z
    simp [lexGraph]
  · simp [lexGraph, h]

theorem lex_apart {x y : V × W} (hne : x.1 ≠ y.1) :
    (lexGraph G J).Adj x y ↔ G.Adj x.1 y.1 :=
  or_iff_left (fun h => hne h.1)

theorem lex_together {x y : V × W} (he : x.1 = y.1) :
    (lexGraph G J).Adj x y ↔ J.Adj x.2 y.2 := by
  simp [lexGraph, he]

/-- A prime graph induced in a lexicographic product is induced in one
factor. A repeated outer coordinate creates a module unless all coincide. -/
theorem prime_projection (hp : IsPrime H) (e : SimpleGraph.Embedding H (lexGraph G J)) :
    Nonempty (SimpleGraph.Embedding H G) ∨ Nonempty (SimpleGraph.Embedding H J) := by
  by_cases hi : Function.Injective (fun u => (e u).1)
  · left
    refine ⟨⟨⟨_, hi⟩, ?_⟩⟩
    intro x y
    change G.Adj (e x).1 (e y).1 ↔ H.Adj x y
    by_cases h : x = y
    · rw [h]
      simp
    · exact (lex_apart (x := e x) (y := e y) (hi.ne h)).symm.trans e.map_rel_iff
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨x, y, hxy, hn⟩ := hi
  have same : ∀ u, (e u).1 = (e x).1 := by
    intro u
    by_contra hu
    apply hp
    refine ⟨{v | (e v).1 = (e x).1}, ⟨x, rfl, y, hxy.symm, hn⟩, ⟨u, hu⟩, ?_⟩
    intro k hk i hi j hj
    change (e k).1 ≠ (e x).1 at hk
    change (e i).1 = (e x).1 at hi
    change (e j).1 = (e x).1 at hj
    rw [← e.map_rel_iff, ← e.map_rel_iff, lex_apart (by rwa [hi]),
      lex_apart (by rwa [hj]), hi, hj]
  right
  have eq (u v : U) := (same u).trans (same v).symm
  exact ⟨⟨⟨fun u => (e u).2, fun u v h => e.injective (Prod.ext (eq u v) h)⟩,
    fun {u v} => (lex_together (x := e u) (y := e v) (eq u v)).symm.trans e.map_rel_iff⟩⟩

theorem lex_free (hp : IsPrime H) (hf : InducedFree H G) (hg : InducedFree H J) :
    InducedFree H (lexGraph G J) :=
  fun ⟨e⟩ => (prime_projection hp e).elim hf hg

end Ehb
