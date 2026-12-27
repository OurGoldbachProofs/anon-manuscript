import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbFamilyPadicBranches
import OddOrderTranscendentalBrauerAndEnriquesTowers.OtbWindowTables

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddOrderTranscendentalBrauerAndEnriquesTowers
namespace Cubic


open Eisen

variable {L : List ℕ}

/-- The residue field above two has size four, so the residue exponent is one. -/
def dyadicSymbol (P : FamilyPoint L 2) : ZMod 3 :=
  (L.length % 3) • inverseThird (reduce w)
    (residueValue (reduce w) (algebraMap (ZMod 2) Four) P)

theorem dyadicSymbol_zero (h : Places L) (hk : ¬3 ∣ L.length) (P : FamilyPoint L 2) :
    dyadicSymbol P = 0 := by
  simp [dyadicSymbol, family_at_two h hk, inverseThird]

def atIndex (h : Places L) (P : FamilyAdeles L) (i : Fin L.length) : ZMod 3 := by
  let q := L.get i
  have : Fact q.Prime := ⟨(h q (L.get_mem i)).1⟩
  exact branchTotal (h q (L.get_mem i)).2.1 (P q)

theorem atIndex_eq (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (P : FamilyAdeles L) (i : Fin L.length) : atIndex h P i = 1 := by
  let q := L.get i
  have : Fact q.Prime := ⟨(h q (L.get_mem i)).1⟩
  exact branchTotal_eq h hn hk (L.get_mem i) (P q)

/-- Sum of the tame symbols at prime divisors of the radical.
At three the radical itself is a cube by `rad_three`. -/
def familyLocalSum (h : Places L) (P : FamilyAdeles L) : ZMod 3 :=
  dyadicSymbol (P 2) + ∑ i, atIndex h P i

theorem familyLocalSum_eq (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (P : FamilyAdeles L) : familyLocalSum h P = (L.length:ZMod 3) := by
  simp [familyLocalSum, dyadicSymbol_zero h hk, atIndex_eq h hn hk]

theorem familyLocalSum_circle (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length)
    (P : FamilyAdeles L) :
    Window.fraction 3 (familyLocalSum h P) = ↑((L.length:ℚ)/3) ∧
    Window.fraction 3 (familyLocalSum h P) ≠ 0 := by
  rw [familyLocalSum_eq h hn hk]
  constructor
  · have e (j : ℤ) : Window.fraction 3 (j:ZMod 3) = ↑((j:ℚ)/3) := by
      simp [Window.fraction]
    simpa using e L.length
  intro he
  exact hk ((ZMod.natCast_eq_zero_iff L.length 3).mp
    (Window.fraction_injective 3 (he.trans (map_zero _).symm)))

theorem familyLocalSum_nonvacuous (h : Places L) (hn : L.Nodup) (hk : ¬3 ∣ L.length) :
    Nonempty (FamilyAdeles L) ∧ (∃ a : ℚ_[3], a^3 = (rad L:ℚ_[3])) ∧
    ∀ P : FamilyAdeles L, Window.fraction 3 (familyLocalSum h P) =
      ↑((L.length:ℚ)/3) ∧ Window.fraction 3 (familyLocalSum h P) ≠ 0 :=
  ⟨local_family_exists h hk, rad_three h, familyLocalSum_circle h hn hk⟩

end Cubic
end OddOrderTranscendentalBrauerAndEnriquesTowers
end
