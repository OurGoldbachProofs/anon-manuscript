import AlonTarsiAndRotaBasisSystems.AtrTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Atr.Exchange.Order4

theorem evenCard : Even (Fintype.card (Fin 4)) := by
  rw [Fintype.card_fin]
  exact ⟨2, rfl⟩

theorem step {a : ℕ} {z : ℤ} (i k x : Fin 4) (h : i ≠ k)
    (v0 v1 v2 v3 : ℤ)
    (p0 : Check (grid 4 a) i k x 0 z v0)
    (p1 : Check (grid 4 a) i k x 1 z v1)
    (p2 : Check (grid 4 a) i k x 2 z v2)
    (p3 : Check (grid 4 a) i k x 3 z v3)
    (hv : v0 + (v1 + (v2 + (v3))) = -z) : value 4 a = z := by
  refine close (i := i) (k := k) (x := x) h z ![v0, v1, v2, v3] ?_ ?_
  · intro t
    fin_cases t
    · exact p0
    · exact p1
    · exact p2
    · exact p3
  · simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact hv

theorem node0 : value 4 0x3333222211110000 = 331776 :=
  (terminal (n := 4) (a := 0x3333222211110000) (by decide +kernel)).trans (by decide)

theorem node1 : value 4 0x3332322211110000 = -82944 :=
  step 2 3 0 (by decide)
    (-82944) (-82944) (-82944) (331776)
    (loop rfl)
    (loop rfl)
    (loop rfl)
    (follow evenCard node0 0x321032103210321032103210321032100123012301230123 (by decide +kernel))
    (by decide)

theorem node2 : value 4 0x3332322121110000 = 20736 :=
  step 1 2 0 (by decide)
    (20736) (20736) (20736) (-82944)
    (loop rfl)
    (loop rfl)
    (loop rfl)
    (follow evenCard node1 0x32121032103032132103210321032102301230123012301 (by decide +kernel))
    (by decide)

theorem node3 : value 4 0x3322332211110000 = 55296 :=
  step 2 3 0 (by decide)
    (55296) (55296) (-82944) (-82944)
    (loop rfl)
    (loop rfl)
    (follow evenCard node1 0x132021302103032132103210321032102301230123012301 (by decide +kernel))
    (follow evenCard node1 0x132021303102302132103210321032102301230123012301 (by decide +kernel))
    (by decide)

theorem node4 : value 4 0x3322332121110000 = -13824 :=
  step 1 2 0 (by decide)
    (-13824) (-13824) (-13824) (55296)
    (loop rfl)
    (loop rfl)
    (loop rfl)
    (follow evenCard node3 0x321032103210321032103210321032103201320132013201 (by decide +kernel))
    (by decide)

theorem node5 : value 4 0x3321322132110000 = -2304 :=
  step 1 2 0 (by decide)
    (-2304) (-2304) (20736) (-13824)
    (loop rfl)
    (loop rfl)
    (follow evenCard node2 0x32121033210321021030321321032101320213013202130 (by decide +kernel))
    (follow evenCard node4 0x321032103021310223102310321032103210321023102310 (by decide +kernel))
    (by decide)

theorem node6 : value 4 0x3321322132101000 = 576 :=
  step 0 1 0 (by decide)
    (576) (576) (576) (-2304)
    (loop rfl)
    (loop rfl)
    (loop rfl)
    (follow evenCard node5 0x13210230213021310230132321032101230123012301230 (by decide +kernel))
    (by decide)

theorem node7 : value 4 0x3321321032102100 = -384 :=
  step 0 1 0 (by decide)
    (-384) (-384) (576) (576)
    (loop rfl)
    (loop rfl)
    (follow evenCard node6 0x32121031320213010321032321032101320213013202130 (by decide +kernel))
    (follow evenCard node6 0x132021302310231020311302231023102310231013202130 (by decide +kernel))
    (by decide)

theorem node8 : value 4 0x3210321032103210 = 576 :=
  step 0 1 0 (by decide)
    (576) (-384) (-384) (-384)
    (loop rfl)
    (follow evenCard node7 0x32121030321210332103210103210320321210303212103 (by decide +kernel))
    (follow evenCard node7 0x31220130312201331203120203113020312201303212103 (by decide +kernel))
    (follow evenCard node7 0x21302130213021321301320302131020213021303212103 (by decide +kernel))
    (by decide)

theorem coefficient : symbolSum (Fin 4) = 576 :=
  (initial (n := 4) (a := 0x3210321032103210) (by decide +kernel)).trans node8

end Atr.Exchange.Order4
