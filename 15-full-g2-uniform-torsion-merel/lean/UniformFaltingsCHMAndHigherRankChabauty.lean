import UniformFaltingsCHMAndHigherRankChabauty.UfcPoints642
import UniformFaltingsCHMAndHigherRankChabauty.UfcPoints738
import UniformFaltingsCHMAndHigherRankChabauty.UfcRemaining
import UniformFaltingsCHMAndHigherRankChabauty.UfcCollection
import UniformFaltingsCHMAndHigherRankChabauty.UfcQuartic
import UniformFaltingsCHMAndHigherRankChabauty.UfcLinear
import UniformFaltingsCHMAndHigherRankChabauty.UfcSplit
import UniformFaltingsCHMAndHigherRankChabauty.UfcHeights
import UniformFaltingsCHMAndHigherRankChabauty.UfcRank

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Ufc

theorem lowerBound {B : ℕ → ℕ → ℕ} (h : Bound21 (B 2 1)) : 738 ≤ B 2 1 :=
  lower738 h

theorem sharpnessWitness :
    ∃ f, SmoothSix f ∧ (¬ ∃ y, On f (none,y)) ∧
      ∃ S : Finset Chart, S.card = 738 ∧ ∀ P ∈ S, On f P :=
  ⟨model738.poly,smooth738,noInfinity738,points738⟩

end Ufc
