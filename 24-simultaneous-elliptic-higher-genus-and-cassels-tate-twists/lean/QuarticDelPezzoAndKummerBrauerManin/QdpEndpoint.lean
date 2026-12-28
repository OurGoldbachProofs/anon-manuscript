module
public import QuarticDelPezzoAndKummerBrauerManin.QdpPencil

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G : Type} [Group G] [Fintype G] (A : Action G) (t : Slot)

noncomputable def endpoint (a : blocks A t) : Matrix G G Bit := by
  classical
  exact Matrix.diagonal (fun g => normRow A g a.val)

omit [Fintype G] in
theorem endpoint_matches : Matches A t (RingHom.id Bit) (endpoint A t) := by
  classical
  constructor
  · intro a i j
    by_cases e : i = j
    · rw [e]
    · simp [endpoint,e,Ne.symm e]
  · intro a i; simp [endpoint]

theorem descent {R : Type} [Field R] [CharP R 2] (e : Bit →+* R) (y : Test)
    {M : blocks A t → Matrix G G R} (hM : Matches A t e M)
    {Z : (G → R) → (G → R)} (hZ : Function.Surjective Z) :
    Solves A t e y M Z ↔ Solves A t (RingHom.id Bit) y (endpoint A t) id :=
  (pencil_iff A t e y hM hZ).trans (pencil_iff A t _ y (endpoint_matches A t)
    Function.surjective_id).symm

theorem solve_evaluation {R : Type} [Field R] [CharP R 2] (e : Bit →+* R)
    {b : HOne A →+ Bit} {y : Test} (h : Reads A t b y)
    {M : blocks A t → Matrix G G R} (hM : Matches A t e M)
    {Z : (G → R) → (G → R)} (hZ : Function.Surjective Z) :
    Solves A t e y M Z ↔ ∀ c, b c = 0 :=
  (pencil_iff A t e y hM hZ).trans (measured_zero A t h).symm

end Qdp
