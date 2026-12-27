import Mathlib
import EffectiveWaringAndMahler.PowerLists

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveWaringAndMahler.SmallSums

theorem squareResidues (x : ℕ) :
    x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  have h := (Nat.mod_modEq x 8).pow 2
  change (x % 8)^2 % 8 = x^2 % 8 at h
  rw [← h]
  have hx := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

theorem modEightObstruction (x y z : ℕ) : (x^2+y^2+z^2) % 8 ≠ 7 := by
  have hx := squareResidues x
  have hy := squareResidues y
  have hz := squareResidues z
  omega

theorem cubeInventory (l : List ℕ) (h : PowerLists.totalPower 3 l ≤ 239) :
    ∃ a b c d e f : ℕ, a+b+c+d+e+f ≤ l.length ∧
      PowerLists.totalPower 3 l = a+8*b+27*c+64*d+125*e+216*f := by
  induction l with
  | nil => exact ⟨0,0,0,0,0,0,by simp,by simp [PowerLists.totalPower]⟩
  | cons x l ih =>
    rw [PowerLists.sumHead] at h ⊢
    obtain ⟨a,b,c,d,e,f,hc,hs⟩ := ih (by omega)
    have hx : x < 7 := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn 3
      omega
    rw [hs,List.length_cons]
    interval_cases x
    · exact ⟨a,b,c,d,e,f,by omega,by ring⟩
    · exact ⟨a+1,b,c,d,e,f,by omega,by ring⟩
    · exact ⟨a,b+1,c,d,e,f,by omega,by ring⟩
    · exact ⟨a,b,c+1,d,e,f,by omega,by ring⟩
    · exact ⟨a,b,c,d+1,e,f,by omega,by ring⟩
    · exact ⟨a,b,c,d,e+1,f,by omega,by ring⟩
    · exact ⟨a,b,c,d,e,f+1,by omega,by ring⟩

set_option maxHeartbeats 800000 in
theorem secondNineCubes : ¬ PowerLists.represents 3 8 239 := by
  rintro ⟨l,hl,he⟩
  obtain ⟨a,b,c,d,e,f,hc,hs⟩ := cubeInventory l he.le
  have hf : f ≤ 1 := by omega
  have hd : d ≤ 3 := by omega
  have hh : e ≤ 1 := by omega
  interval_cases f <;> interval_cases e <;> interval_cases d <;> try omega
  all_goals
    have : c ≤ 8 := by omega
    interval_cases c <;> omega

theorem nineSufficeHere :
    PowerLists.represents 3 9 23 ∧ PowerLists.represents 3 9 239 := by
  exact ⟨⟨[2,2,1,1,1,1,1,1,1],by decide,by decide⟩,
    ⟨[4,4,3,3,3,3,1,1,1],by decide,by decide⟩⟩

theorem eightIsNotUniversal (s : ℕ) (hs : s ≤ 8) : ¬ PowerLists.universal 3 s := by
  intro h
  obtain ⟨l,hl,he⟩ := h 239
  exact secondNineCubes ⟨l,hl.trans hs,he⟩

theorem cubicCutoff {N : ℕ} (h : ∀ n ≥ N, PowerLists.represents 3 7 n) : 239 < N := by
  by_contra! hn
  obtain ⟨l,hl,he⟩ := h 239 hn
  exact secondNineCubes ⟨l,by omega,he⟩

end EffectiveWaringAndMahler.SmallSums

#print axioms EffectiveWaringAndMahler.SmallSums.squareResidues
#print axioms EffectiveWaringAndMahler.SmallSums.modEightObstruction
#print axioms EffectiveWaringAndMahler.SmallSums.cubeInventory
#print axioms EffectiveWaringAndMahler.SmallSums.secondNineCubes
#print axioms EffectiveWaringAndMahler.SmallSums.nineSufficeHere
#print axioms EffectiveWaringAndMahler.SmallSums.eightIsNotUniversal
#print axioms EffectiveWaringAndMahler.SmallSums.cubicCutoff
