import VizingCartesianDominationSystems.VcdSquares

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace VizingCartesianDominationSystems

theorem cycle_square : gamma (SimpleGraph.cycleGraph 4) = 2 ∧
    gamma ((SimpleGraph.cycleGraph 4).boxProd (SimpleGraph.cycleGraph 4)) = 4 ∧
    gamma ((SimpleGraph.cycleGraph 4).boxProd (SimpleGraph.cycleGraph 4)) = gamma (SimpleGraph.cycleGraph 4) * gamma (SimpleGraph.cycleGraph 4) := by
  refine tight_square (SimpleGraph.cycleGraph 4) (cycles 4 _) ?_ (D := {(0,0),(1,2),(2,0),(3,2)}) ?_ (by decide)
  · unfold Near
    decide
  · rintro ⟨x,y⟩
    have h : ∀ i j : Fin 4,
        (((i = 0 ∨ (SimpleGraph.cycleGraph 4).Adj i 0) ∧ j = 0) ∨
          ((j = 0 ∨ (SimpleGraph.cycleGraph 4).Adj j 0) ∧ i = 0)) ∨
        (((i = 1 ∨ (SimpleGraph.cycleGraph 4).Adj i 1) ∧ j = 2) ∨
          ((j = 2 ∨ (SimpleGraph.cycleGraph 4).Adj j 2) ∧ i = 1)) ∨
        (((i = 2 ∨ (SimpleGraph.cycleGraph 4).Adj i 2) ∧ j = 0) ∨
          ((j = 0 ∨ (SimpleGraph.cycleGraph 4).Adj j 0) ∧ i = 2)) ∨
        (((i = 3 ∨ (SimpleGraph.cycleGraph 4).Adj i 3) ∧ j = 2) ∨
          ((j = 2 ∨ (SimpleGraph.cycleGraph 4).Adj j 2) ∧ i = 3)) := by decide
    rcases h x y with a|a|a|a
    · exact ⟨(0,0),by simp,(product_near _ _).mpr a⟩
    · exact ⟨(1,2),by simp,(product_near _ _).mpr a⟩
    · exact ⟨(2,0),by simp,(product_near _ _).mpr a⟩
    · exact ⟨(3,2),by simp,(product_near _ _).mpr a⟩

theorem path_square : gamma (SimpleGraph.pathGraph 4) = 2 ∧
    gamma ((SimpleGraph.pathGraph 4).boxProd (SimpleGraph.pathGraph 4)) = 4 ∧
    gamma ((SimpleGraph.pathGraph 4).boxProd (SimpleGraph.pathGraph 4)) = gamma (SimpleGraph.pathGraph 4) * gamma (SimpleGraph.pathGraph 4) := by
  refine tight_square (SimpleGraph.pathGraph 4) (paths 4 _) ?_ (D := {(0,1),(1,3),(2,0),(3,2)}) ?_ (by decide)
  · unfold Near
    decide
  · rintro ⟨x,y⟩
    have h : ∀ i j : Fin 4,
        (((i = 0 ∨ (SimpleGraph.pathGraph 4).Adj i 0) ∧ j = 1) ∨
          ((j = 1 ∨ (SimpleGraph.pathGraph 4).Adj j 1) ∧ i = 0)) ∨
        (((i = 1 ∨ (SimpleGraph.pathGraph 4).Adj i 1) ∧ j = 3) ∨
          ((j = 3 ∨ (SimpleGraph.pathGraph 4).Adj j 3) ∧ i = 1)) ∨
        (((i = 2 ∨ (SimpleGraph.pathGraph 4).Adj i 2) ∧ j = 0) ∨
          ((j = 0 ∨ (SimpleGraph.pathGraph 4).Adj j 0) ∧ i = 2)) ∨
        (((i = 3 ∨ (SimpleGraph.pathGraph 4).Adj i 3) ∧ j = 2) ∨
          ((j = 2 ∨ (SimpleGraph.pathGraph 4).Adj j 2) ∧ i = 3)) := by decide
    rcases h x y with a|a|a|a
    · exact ⟨(0,1),by simp,(product_near _ _).mpr a⟩
    · exact ⟨(1,3),by simp,(product_near _ _).mpr a⟩
    · exact ⟨(2,0),by simp,(product_near _ _).mpr a⟩
    · exact ⟨(3,2),by simp,(product_near _ _).mpr a⟩

end VizingCartesianDominationSystems
