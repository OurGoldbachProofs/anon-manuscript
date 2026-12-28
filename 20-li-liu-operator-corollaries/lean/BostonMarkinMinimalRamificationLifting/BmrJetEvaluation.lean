import BostonMarkinMinimalRamificationLifting.BmrJetRelation
import BostonMarkinMinimalRamificationLifting.BmrInterfaces
import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps
import BostonMarkinMinimalRamificationLifting.BmrDiagonalSize

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c m d : ℕ}

theorem jet_symbols (F : FrobeniusSystem d) (h : HigherMasseyRealization F) :
    let a := toJet (F (model c m d) (inertia c m) none)
    a.y = 0 ∧ a.xy = 0 ∧ a.yy = 0 := by
  refine h _ (model_two c m d) (inertia c m)
    (fun x => (toJet x).x) (fun x => (toJet x).y)
    (fun x => (toJet x).xy) (fun x => (toJet x).yy)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  rintro (_|(_|i))
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩

end BostonMarkinMinimalRamificationLifting

end
