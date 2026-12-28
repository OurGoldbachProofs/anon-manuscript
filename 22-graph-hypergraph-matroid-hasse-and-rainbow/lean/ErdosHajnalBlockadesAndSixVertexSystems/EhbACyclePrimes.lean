import ErdosHajnalBlockadesAndSixVertexSystems.EhbACycles
import ErdosHajnalBlockadesAndSixVertexSystems.EhbCMask

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ehb

theorem cycle5_code : SimpleGraph.cycleGraph 5 = graph 5 613 := by
  have h : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔ link 613 i j = true := by
    decide +kernel
  ext i j
  exact h i j

theorem cycle6_code : SimpleGraph.cycleGraph 6 = graph 6 17957 := by
  have h : ∀ i j : Fin 6, (SimpleGraph.cycleGraph 6).Adj i j ↔ link 17957 i j = true := by
    decide +kernel
  ext i j
  exact h i j

theorem cycle5_prime : IsPrime (SimpleGraph.cycleGraph 5) := by
  rw [cycle5_code, prime_iff]
  decide +kernel

theorem cycle6_prime : IsPrime (SimpleGraph.cycleGraph 6) := by
  rw [cycle6_code, prime_iff]
  decide +kernel

theorem prism_prime : IsPrime (SimpleGraph.cycleGraph 6)ᶜ :=
  prime_complement.mpr cycle6_prime

/-- Multiplication by two interchanges edges and nonedges of the pentagon. -/
def pentagonDual : SimpleGraph.Embedding (SimpleGraph.cycleGraph 5)
    (SimpleGraph.cycleGraph 5)ᶜ where
  toFun x := 2 * x
  inj' := by
    change ∀ ⦃x y : Fin 5⦄, 2 * x = 2 * y → x = y
    decide +kernel
  map_rel_iff' := by
    change ∀ ⦃x y : Fin 5⦄,
      (SimpleGraph.cycleGraph 5)ᶜ.Adj (2 * x) (2 * y) ↔ (SimpleGraph.cycleGraph 5).Adj x y
    decide +kernel

theorem pentagon_free_compl {V : Type} {G : SimpleGraph V}
    (hf : InducedFree (SimpleGraph.cycleGraph 5) G) :
    InducedFree (SimpleGraph.cycleGraph 5) Gᶜ :=
  inducedFree_compl.mp (by
    rw [compl_compl]
    exact inducedFree_enlarge hf pentagonDual)

end Ehb
