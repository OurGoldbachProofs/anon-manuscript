import GracefulTreeLabelingAndDecompositions.GtlCliqueLimit
import GracefulTreeLabelingAndDecompositions.GtlSmallCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace GracefulTreeLabelingAndDecompositions

def smallRuler (i : Fin 4) := if i.val < 2 then i.val else 2*i.val

theorem clique_four : IsGraceful ⊤ 6 smallRuler := by
  apply graceful_of_finite <;> decide +kernel

theorem clique_three : IsGraceful (⊤ : SimpleGraph (Fin 3)) 3
    (fun i => if i.val < 2 then i.val else 3) := by
  apply graceful_of_finite <;> decide +kernel

theorem complete_iff (n : ℕ) :
    Graceful (⊤ : SimpleGraph (Fin n)) (Nat.choose n 2) ↔ n ≤ 4 := by
  constructor
  · exact fun h => by_contra fun e => clique_obstruction (by omega) h
  · intro e
    match n with
    | 0 => exact ⟨Fin.val,by apply graceful_of_finite <;> decide +kernel⟩
    | 1 => exact ⟨Fin.val,by apply graceful_of_finite <;> decide +kernel⟩
    | 2 => exact ⟨Fin.val,by apply graceful_of_finite <;> decide +kernel⟩
    | 3 => exact ⟨_,clique_three⟩
    | 4 => exact ⟨_,clique_four⟩
    | _ + 5 => omega

end GracefulTreeLabelingAndDecompositions
