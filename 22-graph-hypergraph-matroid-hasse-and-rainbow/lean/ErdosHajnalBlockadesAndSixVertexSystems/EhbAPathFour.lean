import ErdosHajnalBlockadesAndSixVertexSystems.EhbABase
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

variable {V : Type} {G : SimpleGraph V} {a b c d : V}

/-- Pointwise embedding criterion for an induced four-vertex path.
The endpoint inequality is essential: without it a triangle could qualify. -/
theorem path4_of_chain (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d) (had : ¬ G.Adj a d) (hne : a ≠ d) :
    Nonempty (SimpleGraph.Embedding (SimpleGraph.pathGraph 4) G) := by
  have nac : a ≠ c := by rintro rfl; exact had hcd
  have nbd : b ≠ d := by rintro rfl; exact had hab
  let f : Fin 4 → V := ![a,b,c,d]
  have hi : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [f, hab.ne, hbc.ne, hcd.ne, nac, nbd, hne, hab.ne.symm, hbc.ne.symm,
        hcd.ne.symm, nac.symm, nbd.symm, hne.symm]
  refine ⟨⟨⟨f, hi⟩, ?_⟩⟩
  intro x y
  change G.Adj (f x) (f y) ↔ _
  have hca : ¬ G.Adj c a := fun h => hac h.symm
  have hdb : ¬ G.Adj d b := fun h => hbd h.symm
  have hda : ¬ G.Adj d a := fun h => had h.symm
  fin_cases x <;> fin_cases y <;>
    simp [f, SimpleGraph.pathGraph_adj, hab, hbc, hcd, hac, hbd, had,
      hab.symm, hbc.symm, hcd.symm, hca, hdb, hda]

theorem path4_to_compl :
    Nonempty (SimpleGraph.Embedding (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 4)ᶜ) := by
  apply path4_of_chain (a := 2) (b := 0) (c := 3) (d := 1)
  all_goals simp [SimpleGraph.pathGraph_adj]

theorem path4_free_compl (hf : InducedFree (SimpleGraph.pathGraph 4) G) :
    InducedFree (SimpleGraph.pathGraph 4) Gᶜ := by
  obtain ⟨e⟩ := path4_to_compl
  have h : InducedFree (SimpleGraph.pathGraph 4)ᶜ Gᶜ := inducedFree_compl.mpr hf
  intro he
  obtain ⟨f⟩ := he
  have eg : SimpleGraph.Embedding (SimpleGraph.pathGraph 4)ᶜ (SimpleGraph.pathGraph 4) :=
    by simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv e
  exact h ⟨eg.trans f⟩

end Ehb
