module
public import QuarticDelPezzoAndKummerBrauerManin.QdpChecks
public import QuarticDelPezzoAndKummerBrauerManin.QdpDiagonal
public import QuarticDelPezzoAndKummerBrauerManin.QdpEvaluation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Qdp

variable {G R : Type} [Group G] [Fintype G] [Field R] [CharP R 2]
  (A : Action G) (t : Slot) (e : Bit →+* R)

structure Matches (M : blocks A t → Matrix G G R) : Prop where
  sym : ∀ a i j, M a i j = M a j i
  diag : ∀ a i, M a i i = e (normRow A i a.val)

def Solves (y : Test) (M : blocks A t → Matrix G G R) (Z : (G → R) → (G → R)) : Prop :=
  ∃ x, ∀ a : blocks A t, quad (M a) (Z x) = e (y a.val)

theorem pencil_value {M : blocks A t → Matrix G G R} (hM : Matches A t e M)
    (x : G → R) (a : blocks A t) :
    quad (M a) x = ∑ i, e (normRow A i a.val) * (x i)^2 := by
  rw [diagonal_cancellation _ (hM.sym a)]
  simp only [hM.diag]

theorem pencil_iff (y : Test) {M : blocks A t → Matrix G G R} (hM : Matches A t e M)
    {Z : (G → R) → (G → R)} (hZ : Function.Surjective Z) :
    Solves A t e y M Z ↔ ∀ a ∈ code A t, y a = 0 := by
  classical
  constructor
  · rintro ⟨x,hx⟩ a ha
    let a' : blocks A t := ⟨a,code_le_blocks A t ha⟩
    have hz (i : G) : normRow A i a'.val = 0 := (show Admissible A t a from ha).rows i
    have q := hx a'
    rw [pencil_value A t e hM] at q
    simp only [hz,map_zero,zero_mul,Finset.sum_const_zero] at q
    exact e.injective (q.symm.trans (map_zero e).symm)
  · intro h
    obtain ⟨i,hi⟩ := (norm_syndrome A t y).mp h
    obtain ⟨x,hx⟩ := hZ (Pi.single i 1)
    refine ⟨x,fun a => ?_⟩
    rw [hx,pencil_value A t e hM,hi]
    simp [Pi.single_apply]

end Qdp
