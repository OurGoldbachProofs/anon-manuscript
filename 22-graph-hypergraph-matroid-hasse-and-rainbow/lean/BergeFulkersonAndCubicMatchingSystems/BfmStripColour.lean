import BergeFulkersonAndCubicMatchingSystems.BfmPoleVerify

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Strip

/-- Read the two far ports in reverse physical order. -/
def Pass (a b c d : Fin 15) : Prop :=
  inRow 2 (fourPole a.val b.val) d.val c.val = true

def stable : Bool :=
  allBelow 15 fun a => allBelow 15 fun b =>
  eachPair 2 (fourPole a b) fun d c =>
    inRow 2 (fourPole c d) d c &&
    eachPair 2 (fourPole c d) fun y x => inRow 2 (fourPole a b) y x

theorem stableValid : stable = true := by decide +kernel

theorem passIdem {a b c d : Fin 15} (h : Pass a b c d) :
    Pass c d c d ∧ ∀ x y, Pass c d x y → Pass a b x y := by
  have all := stableValid
  unfold stable at all
  have t := applyPair h (applyBelow b.isLt (applyBelow a.isLt all))
  obtain ⟨idp,comp⟩ := (Bool.and_eq_true _ _).mp t
  exact ⟨idp,fun _ _ he => applyPair he comp⟩

/-- n further blocks in series after the initial block. -/
def Series : Nat → Fin 15 → Fin 15 → Fin 15 → Fin 15 → Prop
  | 0,a,b,c,d => Pass a b c d
  | n+1,a,b,c,d => ∃ i j, Series n a b i j ∧ Pass i j c d

theorem seriesIff (n : Nat) (a b c d : Fin 15) : Series n a b c d ↔ Pass a b c d := by
  induction n generalizing c d with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨i,j,hi,hj⟩
      exact (passIdem ((ih i j).mp hi)).2 c d hj
    · intro h
      exact ⟨c,d,(ih _ _).mpr h,(passIdem h).1⟩

/-- Three arms, allowing an independent positive strip length at
each of the six four-pole sites. Each green star is the subdivided link. -/
def ArmState (n m : Nat) (g l t b r s u v : Fin 15) : Prop :=
  Line g.val t.val b.val ∧ Series n l t s r ∧ Series m l b v u

theorem projectArm {n m : Nat} {g l t b r s u v : Fin 15}
    (h : ArmState n m g l t b r s u v) : inRow 11 (arm g r u) s v = true :=
  restrictF (certifyF _ g.isLt) h.1 l.isLt ((seriesIff _ _ _ _ _).mp h.2.1)
    ((seriesIff _ _ _ _ _).mp h.2.2)

theorem excludeStrips {a b c d e f : Nat} {g h i x y z r s t u v w j k l p q o : Fin 15}
    (center : Line g h i)
    (first : ArmState a b g x j k r s u v)
    (second : ArmState c d h y l p s t v w)
    (thirdArm : ArmState e f i z q o t r w u) : False :=
  excludeRing (certifyRing _ g.isLt) center r.isLt u.isLt
    (projectArm first) (projectArm second) (projectArm thirdArm)

end Strip

end Bfm
