module
public import QuarticDelPezzoAndKummerBrauerManin.QdpLineAction
public import QuarticDelPezzoAndKummerBrauerManin.QdpLifting
public import QuarticDelPezzoAndKummerBrauerManin.QdpPicCycles

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

/-- Simultaneous parity and a single norm character. The input is an additive
evaluation on the actual quotient of integral crossed homomorphisms. -/
theorem all_actions {G K : Type} [Group G] [Fintype G] [Field K] [CharP K 2]
    (A : Action G) (t : Slot) (ht : Pivot A t) (b : HOne A →+ Bit)
    (M : blocks A t → Matrix G G (LaurentSeries K)) (hM : Matches A t (includeBit K) M)
    (Z : (G → LaurentSeries K) ≃ₗ[LaurentSeries K] (G → LaurentSeries K)) :
    (Module.finrank Bit (code A t) ≤ 2) ∧ ∃ y, Reads A t b y ∧
      ((∀ c, b c = 0) ↔ Solves A t (includeBit K) y M Z) ∧
      (Solves A t (includeBit K) y M Z ↔ Solves A t (RingHom.id Bit) y (endpoint A t) id) ∧
      (Solves A t (RingHom.id Bit) y (endpoint A t) id ↔
        ∃ g : G, ∀ a : blocks A t, y a.val = normRow A g a.val) := by
  let _ : CharP (LaurentSeries K) 2 := laurent_two
  obtain ⟨y,hy⟩ := extend_evaluation A t b
  exact ⟨rank_bound A t ht,y,hy,(solve_evaluation A t _ hy hM Z.surjective).symm,
    descent A t _ _ hM Z.surjective,
    (pencil_iff A t _ y (endpoint_matches A t) Function.surjective_id).trans
      (norm_syndrome A t y)⟩

end Qdp
