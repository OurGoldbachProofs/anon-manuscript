import NoetherCalogeroMoserAndBrauerObstructions.NcmBLocalSplitting
import NoetherCalogeroMoserAndBrauerObstructions.NcmBDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

def brauerA : Brauer64 := ⟨1,0,0,0⟩
def brauerB : Brauer64 := ⟨0,1,0,0⟩
def brauerC : Brauer64 := ⟨0,0,1,0⟩

theorem brauerRelationA :
    brauerC^2 * brauerA = brauerA * brauerC^2 * brauerC^4 := by
  rfl

theorem brauerRelationB :
    brauerC * brauerB = brauerB * brauerC * brauerC^4 := by
  rfl

theorem brauerDefectA :
    brauerWordDefect brauerAlpha (brauerC^2) brauerA (brauerC^4) = 0 := by
  change (0 : BrauerPhase) - 0 - 0 = 0
  simp

theorem brauerDefectB :
    brauerWordDefect brauerAlpha brauerC brauerB (brauerC^4) = -brauerHalf := by
  change (0 : BrauerPhase) - brauerHalf - 0 = -brauerHalf
  simp

theorem brauerClass_ne_zero : brauerClass ≠ 0 := by
  apply bogomolov_defect_obstruction brauerRepresentative _ _ _ _ _
    brauerRelationA brauerRelationB
  change brauerWordDefect brauerAlpha _ _ _ ≠ brauerWordDefect brauerAlpha _ _ _
  rw [brauerDefectA, brauerDefectB]
  exact Ne.symm (neg_ne_zero.mpr brauerHalf_ne_zero)

theorem bogomolov_brauer64_nonzero : Nontrivial (BogomolovMultiplier Brauer64) :=
  ⟨⟨brauerClass,0,brauerClass_ne_zero⟩⟩

theorem order64_bogomolov_certificate :
    Fintype.card Brauer64 = 64 ∧
    ∃ a : BogomolovMultiplier Brauer64, a ≠ 0 ∧ a+a = 0 :=
  ⟨card_brauer64,brauerClass,brauerClass_ne_zero,brauerClass_double⟩

end NoetherCalogeroMoserAndBrauerObstructions
