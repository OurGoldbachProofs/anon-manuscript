import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCoverPrefix0
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCoverPrefix1
import CaccettaHaggkvistFlagAlgebraSystems.ChcFiveCoverPrefix2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Chc.Five

/-- Every assignment on the ten pairs is either cyclic or a relabelling
of a tested representative. -/
theorem all_checked (s : Score) (hn : Negative s) (a b c d e f g h i j : Mark) :
    Checked s a b c d e f g h i j := by
  cases a <;> cases b <;> cases c
  · exact prefix000 s hn e f h d g i j
  · exact prefix001 s hn e f h d g i j
  · exact prefix002 s hn e f h d g i j
  · exact prefix010 s hn e f h d g i j
  · exact prefix011 s hn e f h d g i j
  · exact prefix012 s hn e f h d g i j
  · exact prefix020 s hn e f h d g i j
  · exact prefix021 s hn e f h d g i j
  · exact prefix022 s hn e f h d g i j
  · exact prefix100 s hn e f h d g i j
  · exact prefix101 s hn e f h d g i j
  · exact prefix102 s hn e f h d g i j
  · exact prefix110 s hn e f h d g i j
  · exact prefix111 s hn e f h d g i j
  · exact prefix112 s hn e f h d g i j
  · exact prefix120 s hn e f h d g i j
  · exact prefix121 s hn e f h d g i j
  · exact prefix122 s hn e f h d g i j
  · exact prefix200 s hn e f h d g i j
  · exact prefix201 s hn e f h d g i j
  · exact prefix202 s hn e f h d g i j
  · exact prefix210 s hn e f h d g i j
  · exact prefix211 s hn e f h d g i j
  · exact prefix212 s hn e f h d g i j
  · exact prefix220 s hn e f h d g i j
  · exact prefix221 s hn e f h d g i j
  · exact prefix222 s hn e f h d g i j

theorem negative_draw {V : Type} {A : V → V → Prop} (ho : Oriented A)
    (ht : ¬ Triangle A) (s : Score) (hn : Negative s) (x y z w u : V) :
    orbit s (mark A x y) (mark A x z) (mark A x w) (mark A x u)
      (mark A y z) (mark A y w) (mark A y u) (mark A z w) (mark A z u) (mark A w u) < 0 := by
  apply all_checked s hn
  exact ⟨valid_draw ho ht x y z w, no_cyclic ho ht x y u, no_cyclic ho ht x z u,
    no_cyclic ho ht x w u, no_cyclic ho ht y z u, no_cyclic ho ht y w u,
    no_cyclic ho ht z w u⟩

end Chc.Five
