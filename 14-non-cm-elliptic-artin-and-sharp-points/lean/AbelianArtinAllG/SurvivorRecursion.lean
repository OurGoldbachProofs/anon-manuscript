import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace AbelianArtinAllG.SurvivorRecursion

/-- Six polynomial coefficients. The two sums separate the signs in
inclusion and exclusion, with the zero polynomial removed. -/
def count (s d i : Nat) : Nat :=
  let k := d-i
  let r := 6-i
  let pos := (s^r-1) + k.choose 2*(s^(r-2)-1) + k.choose 4*(s^(r-4)-1)
  let neg := k*(s^(r-1)-1) + k.choose 3*(s^(r-3)-1) + k.choose 5*(s^(r-5)-1)
  pos-neg

def linearSize (s : Nat) := s*(s-1)^2*(s+1)

def singleRow (s : Nat) := (s+1)*(s^2-s-1)

def credit (s d before singleton : Nat) :=
  (linearSize s - singleRow s - 1) * s^6 * before +
  singleRow s * (count s d 0 * before + (2*d-14)*count s d 1*singleton)

def audit (s u v a b : Nat) : Bool :=
  (List.range s).all fun i =>
    decide (linearSize s*s^6*a ≤ credit s (i+1) u 0) &&
    decide (linearSize s*s^6*b ≤ credit s (i+1) v u)

theorem singleton_min (d n c : Nat) (h : c+2*(d-c) ≤ n) :
    2*d-n ≤ c := by omega

theorem certified (s u v a b d : Nat) (ha : audit s u v a b = true)
    (hd : 0 < d) (hs : d ≤ s) :
    linearSize s*s^6*a ≤ credit s d u 0 ∧
    linearSize s*s^6*b ≤ credit s d v u := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [audit, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ha j hs

theorem tail13 : 1000000-13*17175 = (776725 : Nat) := by decide
theorem tail14 : 1000000-7*17175 = (879775 : Nat) := by decide

set_option maxRecDepth 8000 in
theorem checks :
    audit 13 776725 879775 735091 848493 = true ∧
    audit 11 735091 848493 687717 807496 = true ∧
    audit 7 687717 807496 613518 720373 = true ∧
    audit 5 613518 720373 514275 603845 = true ∧
    audit 3 514275 603845 352770 414211 = true ∧
    audit 2 352770 414211 161686 189846 = true := by
  decide +kernel

theorem terminal : 189846*20000 > (188000 + 1000)*20000 + 14*(1000000 : Nat) := by decide

theorem intersection_limit (x y z : Nat) (a : x+y ≤ 8) (b : y+z ≤ 8) (c : z+x ≤ 8) :
    x+y+z ≤ 12 := by omega

theorem boundary_partition (x y z : Nat) (a : x+y ≤ 8) (b : y+z ≤ 8) (c : z+x ≤ 8)
    (h : 12 ≤ x+y+z) : x = 4 ∧ y = 4 ∧ z = 4 := by omega

end AbelianArtinAllG.SurvivorRecursion

#print axioms AbelianArtinAllG.SurvivorRecursion.singleton_min
#print axioms AbelianArtinAllG.SurvivorRecursion.certified
#print axioms AbelianArtinAllG.SurvivorRecursion.tail13
#print axioms AbelianArtinAllG.SurvivorRecursion.tail14
#print axioms AbelianArtinAllG.SurvivorRecursion.checks
#print axioms AbelianArtinAllG.SurvivorRecursion.terminal
#print axioms AbelianArtinAllG.SurvivorRecursion.intersection_limit
#print axioms AbelianArtinAllG.SurvivorRecursion.boundary_partition
