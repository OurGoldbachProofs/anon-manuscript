import ErdosHajnalBlockadesAndSixVertexSystems.EhbAAPS
import ErdosHajnalBlockadesAndSixVertexSystems.EhbACutClique
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCModules

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V}

/-- Retain one representative `i` of a module, then substitute the induced
graph on the module at `i`. The original graph embeds back by the identity
on the underlying vertices. -/
theorem recover_module (S : Set V) (i : V) (hi : i ∈ S)
    (hm : ∀ k, k ∉ S → ∀ x ∈ S, ∀ y ∈ S, G.Adj k x ↔ G.Adj k y) :
    Nonempty (SimpleGraph.Embedding G
      (subst (G.induce (insert i Sᶜ)) ⟨i, Set.mem_insert i _⟩ (G.induce S))) := by
  classical
  let T : Set V := insert i Sᶜ
  let a : T := ⟨i, Set.mem_insert i _⟩
  let out (x : V) (h : x ∉ S) : {u : T // u ≠ a} :=
    ⟨⟨x, Or.inr h⟩, fun he => h ((show x = i from congrArg Subtype.val he).symm ▸ hi)⟩
  let f : V → {u : T // u ≠ a} ⊕ S :=
    fun x => if h : x ∈ S then Sum.inr ⟨x,h⟩ else Sum.inl (out x h)
  let g : {u : T // u ≠ a} ⊕ S → V := Sum.elim (fun x => x.val.val) Subtype.val
  have hg : Function.LeftInverse g f := by
    intro x
    by_cases h : x ∈ S <;> simp [g, f, h, out]
  refine ⟨⟨⟨f, hg.injective⟩, ?_⟩⟩
  intro x y
  change (subst (G.induce T) a (G.induce S)).Adj (f x) (f y) ↔ G.Adj x y
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [f, hx, hy, ↓reduceDIte]
  · rfl
  · exact (G.adj_comm i y).trans ((hm y hy i hi x hx).trans (G.adj_comm y x))
  · exact hm x hx i hi y hy
  · rfl

theorem eh_of_module [Finite V] (hm : HasModule G)
    (hsmall : ∀ S : Set V, Nat.card S < Nat.card V → HasEH (G.induce S)) :
    HasEH G := by
  obtain ⟨S, ⟨i, hi, j, hj, hij⟩, ⟨k, hk⟩, h⟩ := hm
  obtain ⟨e⟩ := recover_module S i hi h
  have hj' : j ∉ insert i Sᶜ := by simp [hij.symm, hj]
  apply eh_mono e
  exact eh_subst _ (hsmall _ (part_smaller ⟨j, hj'⟩)) (hsmall _ (part_smaller ⟨k, hk⟩))

/-- A minimal counterexample, even just under proper induced subgraphs, is prime. -/
theorem minimal_counterexample_prime [Finite V] (hf : ¬ HasEH G)
    (hsmall : ∀ S : Set V, Nat.card S < Nat.card V → HasEH (G.induce S)) :
    IsPrime G :=
  fun hm => hf (eh_of_module hm hsmall)

/-- Transfer an all-graphs result through order `m` to every decomposable
graph of order at most `m+1`. The premise is confined to smaller orders. -/
theorem eh_module_succ {m : ℕ} [Finite V] (hn : Nat.card V ≤ m + 1) (hm : HasModule G)
    (hsmall : ∀ k ≤ m, ∀ H : SimpleGraph (Fin k), HasEH H) : HasEH G := by
  apply eh_of_module hm
  intro S hs
  let _ := Fintype.ofFinite S
  let e := SimpleGraph.Iso.comap (Fintype.equivFin S).symm (G.induce S)
  rw [Nat.card_eq_fintype_card] at hs
  exact eh_mono e.symm.toEmbedding (hsmall _ (by omega) _)

theorem eh_six_decomposable {H : SimpleGraph (Fin 6)} (hm : HasModule H)
    (hsmall : ∀ k ≤ 5, ∀ J : SimpleGraph (Fin k), HasEH J) : HasEH H :=
  eh_module_succ (by simp) hm hsmall

end Ehb
