import CentralSimpleAlgebrasAndCubics.EisenWildNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Eisen

/-! Exact unit norm image modulo nine. The forward check has eighteen inputs.
The reverse check returns explicit witnesses in the prime subring. -/

namespace Wild

def digitLift (x : ZMod 3) : ZMod 9 := x.val

lemma ternary (t : ZMod 9) :
    t^3 = digitLift (down t)^3 ∧ 3*t = 3*digitLift (down t) := by
  have h : ∀ t : ZMod 9, t^3 = digitLift (down t)^3 ∧
      3*t = 3*digitLift (down t) := by decide
  exact h t

lemma norm_digit (a b c : ZMod 9) :
    sNorm a b c = sNorm (digitLift (down a)) (digitLift (down b)) (digitLift (down c)) ∧
    bNorm a b c = bNorm (digitLift (down a)) (digitLift (down b)) (digitLift (down c)) := by
  constructor
  · rw [sNorm,sNorm,(ternary a).1,(ternary b).1,(ternary c).1]
  · rw [bNorm,bNorm,(ternary b).1]
    linear_combination (4*b*c) * (ternary a).2 +
      (4*digitLift (down a)*c) * (ternary b).2 +
      (4*digitLift (down a)*digitLift (down b)) * (ternary c).2

lemma image_table :
    ∀ i j k : ZMod 3, i ≠ 0 →
      digit (bNorm (digitLift i) (digitLift j) (digitLift k) *
        sNorm (digitLift i) (digitLift j) (digitLift k) ^ 5) = 0 := by
  decide

lemma witness_table :
    ∀ s b : ZMod 9, down s ≠ 0 → digit (b * s ^ 5) = 0 →
      ∃ i j k : ZMod 3, i ≠ 0 ∧ s = sNorm (digitLift i) (digitLift j) (digitLift k) ∧
        b = bNorm (digitLift i) (digitLift j) (digitLift k) := by
  decide +kernel

lemma norm_vanish (a b c : E) (ha : ramified a ≠ 0) : character (N a b c) = 0 := by
  obtain ⟨hs,hb⟩ := norm_digit (S a) (S b) (S c)
  rw [character,slope,B_N _ _ _ ha,S_N,hs,hb]
  exact image_table _ _ _ (by rwa [down_S])

lemma S_cast (i : ZMod 3) : S (i.val : E) = digitLift i := by
  fin_cases i <;> decide

lemma ramified_cast (i : ZMod 3) : ramified (i.val : E) = i := by
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem kernel (x : E) (hx : ramified x ≠ 0) :
    character x = 0 ↔ ∃ a b c : E, ninth x = ninth (N a b c) := by
  constructor
  · intro h
    obtain ⟨i,j,k,hi,hs,hb⟩ := witness_table (S x) (B x) (by rwa [down_S]) h
    refine ⟨i.val,j.val,k.val,(ninth_coords _ _).mpr ?_⟩
    have hn : ramified (i.val : E) ≠ 0 := by rwa [ramified_cast]
    rw [S_N,B_N _ _ _ hn,S_cast,S_cast,S_cast]
    exact ⟨hs,hb⟩
  · rintro ⟨a,b,c,h⟩
    have hr : ramified a ≠ 0 := by
      intro he
      apply hx
      rw [← down_S,(ninth_coords _ _).mp h |>.1,down_S,ramified_N,he]
      decide
    exact (character_congr h).trans (norm_vanish _ _ _ hr)

theorem chartObstruction (z : E) (hr : (9 : ℤ) ∣ z.re) (hi : ¬ (3 : ℤ) ∣ z.im) :
    character z = 1 ∧ ¬ ∃ a b c : E, ninth z = ninth (N a b c) := by
  obtain ⟨hu,h⟩ := chart_one z hr hi
  rw [← kernel _ hu,h]
  exact ⟨rfl,one_ne_zero⟩

end Wild

end Eisen
end CentralSimpleAlgebrasAndCubics
