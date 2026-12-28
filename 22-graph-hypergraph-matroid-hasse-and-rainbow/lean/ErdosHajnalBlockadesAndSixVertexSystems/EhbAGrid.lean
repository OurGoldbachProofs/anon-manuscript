import ErdosHajnalBlockadesAndSixVertexSystems.EhbATransversals
import ErdosHajnalBlockadesAndSixVertexSystems.EhbASubstitution
import ErdosHajnalBlockadesAndSixVertexSystems.EhbAPowers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {U V W : Type} {m b k l : ℕ}
  {H : SimpleGraph U} {J : SimpleGraph W} {G : SimpleGraph V}

/-- The graph seen by a transversal is an induced subgraph. -/
def selection (grid : (Fin m × Fin b) ↪ V) (f : Transversal m b) :
    Fin m ↪ V where
  toFun i := grid (i, f i)
  inj' := fun _ _ h => congrArg Prod.fst (grid.injective h)

theorem transversal_copy [Finite V] (h : PolynomialEH H k)
    (grid : (Fin m × Fin b) ↪ V) (hwide : homNum G ^ k < m)
    (f : Transversal m b) :
    Nonempty (SimpleGraph.Embedding H (G.comap (selection grid f))) := by
  apply copy_when_large h
  rw [Fintype.card_fin]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left
    (homNum_mono (SimpleGraph.Embedding.comap (selection grid f) G)) k) hwide

theorem transversal_tips [Fintype U] (a : U)
    (grid : (Fin (m + 1) × Fin b) ↪ V)
    (e : ∀ f : Transversal (m + 1) b, SimpleGraph.Embedding H (G.comap (selection grid f)))
    {r : ℕ} (hb : (m + 1) ^ Fintype.card U * r < b) :
    ∃ (s : Finset (Transversal (m + 1) b)) (E : s → SimpleGraph.Embedding H G),
      r < s.card ∧ Function.Injective (fun x => E x a) ∧
      ∀ x y u, u ≠ a → E x u = E y u := by
  let col := fun f u => e f u
  obtain ⟨s, hs, ht⟩ := many_completions a col hb
  let E : s → SimpleGraph.Embedding H G :=
    fun x => (e x.val).trans (SimpleGraph.Embedding.comap (selection grid x.val) G)
  refine ⟨s, E, hs, ?_, ?_⟩
  · intro x y he
    have hxy := ht _ x.property _ y.property
    exact Subtype.ext (traceWithout_inj a col hxy (congrArg Prod.snd (grid.injective he)))
  · intro x y u hu
    obtain ⟨hc, hfix⟩ := traceWithout_fixed a col (ht _ x.property _ y.property)
    change grid (col x.val u, x.val (col x.val u)) = grid (col y.val u, y.val (col y.val u))
    rw [← hc, hfix _ ((e x.val).injective.ne hu)]

/-- Finite grid substitution, before any rounding to powers.
Every transversal supplies a copy of the outer graph. A large fibre
of the deletion trace supplies the inner graph. -/
theorem grid_subst [Fintype U] [Finite V] (a : U)
    (hH : PolynomialEH H k) (hJ : PolynomialEH J l)
    (grid : (Fin (m + 1) × Fin b) ↪ V) (hm : homNum G ^ k < m + 1)
    (hb : (m + 1) ^ Fintype.card U * homNum G ^ l < b) :
    Nonempty (SimpleGraph.Embedding (subst H a J) G) := by
  classical
  let e := fun f => Classical.choice (transversal_copy hH grid hm f)
  obtain ⟨s, E, hs, hi, hfix⟩ := transversal_tips a grid e hb
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hs)
  let tips : s ↪ V := ⟨fun x => E x a, hi⟩
  have hn : homNum (G.comap tips) ^ l < Fintype.card s := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left
      (homNum_mono (SimpleGraph.Embedding.comap tips G)) l) hs
  obtain ⟨i⟩ := copy_when_large hJ hn
  exact subst_from_tips a E ⟨f,hf⟩ (fun x => hfix x ⟨f,hf⟩) hi i

end Ehb
