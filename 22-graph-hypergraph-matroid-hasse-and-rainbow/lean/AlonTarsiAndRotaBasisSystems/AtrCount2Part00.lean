import AlonTarsiAndRotaBasisSystems.AtrTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Atr.Exchange.Order2

theorem evenCard : Even (Fintype.card (Fin 2)) := by
  rw [Fintype.card_fin]
  exact ⟨1, rfl⟩

theorem step {a : ℕ} {z : ℤ} (i k x : Fin 2) (h : i ≠ k)
    (v0 v1 : ℤ)
    (p0 : Check (grid 2 a) i k x 0 z v0)
    (p1 : Check (grid 2 a) i k x 1 z v1)
    (hv : v0 + (v1) = -z) : value 2 a = z := by
  refine close (i := i) (k := k) (x := x) h z ![v0, v1] ?_ ?_
  · intro t
    fin_cases t
    · exact p0
    · exact p1
  · simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact hv

theorem node0 : value 2 0x1100 = 4 :=
  (terminal (n := 2) (a := 0x1100) (by decide +kernel)).trans (by decide)

theorem node1 : value 2 0x1010 = -2 :=
  step 0 1 0 (by decide)
    (-2) (4)
    (loop rfl)
    (follow evenCard node0 0x1010101001010101 (by decide +kernel))
    (by decide)

theorem coefficient : symbolSum (Fin 2) = -2 :=
  (initial (n := 2) (a := 0x1010) (by decide +kernel)).trans node1

end Atr.Exchange.Order2
