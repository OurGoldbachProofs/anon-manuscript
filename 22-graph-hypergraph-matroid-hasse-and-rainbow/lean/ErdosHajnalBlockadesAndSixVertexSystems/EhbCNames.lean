import ErdosHajnalBlockadesAndSixVertexSystems.EhbCPairs
import ErdosHajnalBlockadesAndSixVertexSystems.EhbDChase
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

theorem cycle_mask : SimpleGraph.cycleGraph 6 = graph 6 17957 := by
  ext i j
  revert i j
  decide +kernel

theorem path_mask : SimpleGraph.pathGraph 6 = graph 6 16933 := by
  ext i j
  simp only [SimpleGraph.pathGraph_adj]
  revert i j
  decide +kernel

theorem cycle_number : Same (SimpleGraph.cycleGraph 6) (graph 6 3440) := by
  rw [cycle_mask]
  exact match_iso (p := 169632) (by decide +kernel)

theorem path_number : Same (SimpleGraph.pathGraph 6) (graph 6 1196) := by
  rw [path_mask]
  exact match_iso (p := 165516) (by decide +kernel)

theorem tn_number : Same (graph 6 11813) (graph 6 1270) :=
  match_iso (p := 86283) (by decide +kernel)

/-- A triangle per layer and a matching between equal columns. -/
def prism := SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph Bool)

def coordinates (i : Fin 6) : Fin 3 × Bool :=
  (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩, i.val % 2 == 1)

theorem prism_is_complement : Same (SimpleGraph.cycleGraph 6)ᶜ prism := by
  have inj : Function.Injective coordinates := by
    unfold Function.Injective
    decide +kernel
  let e := Equiv.ofBijective coordinates ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp⟩)
  refine ⟨⟨e, ?_⟩⟩
  intro i j
  change prism.Adj (coordinates i) (coordinates j) ↔ _
  simp only [prism, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]
  revert i j
  decide +kernel

end Ehb
