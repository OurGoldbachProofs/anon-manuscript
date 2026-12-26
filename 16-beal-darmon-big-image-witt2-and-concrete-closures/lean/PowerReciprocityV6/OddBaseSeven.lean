import PowerReciprocityV3.OddSymbols

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000

namespace SignedNormTest
open OddHilbert

/-- The signed coefficient is taken modulo each residue characteristic. -/
def gap (p : ℕ) (a : ℤ) (h : ℕ) (q t : ℕ) (R : List ℕ) : Prop :=
  q.Prime ∧ (1-a).natAbs = 2^h ∧ (t^p : ℤ) ≡ a [ZMOD q] ∧
  ∃ e w : Entry, e.q = q ∧ e.t = t ∧ w.q = 2 ∧ w.t = 1 ∧
    (∀ v, fieldLog p e v ↔ v = e.E) ∧
    (∀ v, fieldLog p w v ↔ v = w.E) ∧
    ∀ v u, fieldLog p e v → fieldLog p w u →
      ∀ i ∈ [0,1,2], (v+i*h*u)%p ∉ R

theorem certify {p h : ℕ} {a : ℤ} {e w : Entry} {R : List ℕ}
    (hp : p.Prime) (hq : e.q.Prime) (ha : (1-a).natAbs = 2^h)
    (ht : (e.t^p : ℤ) ≡ a [ZMOD e.q]) (hw : w.q = 2) (hw' : w.t = 1)
    (hi : indicesOK p) (he : valid p (e.t^p%e.q) e) (hz : valid p 1 w)
    (hne : ∀ i ∈ [0,1,2], (e.E+i*h*w.E)%p ∉ R) : gap p a h e.q e.t R := by
  have h₁ := fieldLog_iff hp hi he hq
  have h₂ := fieldLog_iff hp hi hz (by rw [hw]; decide)
  refine ⟨hq,ha,ht,e,w,rfl,rfl,hw,hw',h₁,h₂,?_⟩
  intro v u hv hu
  rw [(h₁ _).mp hv,(h₂ _).mp hu]
  exact hne

theorem quintic : gap 5 (-7) 3 37 25 [1] := by
  apply certify (e := ⟨37,25,4,0,0⟩) (w := ⟨2,1,4,4,1⟩)
  all_goals decide +kernel

theorem septic : gap 7 (-7) 3 19 12 [0] := by
  apply certify (e := ⟨19,12,6,5,0⟩) (w := ⟨2,1,3,1,1⟩)
  all_goals decide +kernel

theorem eleventh : gap 11 (-7) 3 29 9 [9] := by
  apply certify (e := ⟨29,9,10,10,0⟩) (w := ⟨2,1,10,8,1⟩)
  all_goals decide +kernel

theorem thirteenThree : gap 13 3 1 73 3 [11] := by
  apply certify (e := ⟨73,3,4,2,0⟩) (w := ⟨2,1,12,8,1⟩)
  all_goals decide +kernel

theorem thirteenFive : gap 13 5 2 43 33 [0] := by
  apply certify (e := ⟨43,33,6,12,0⟩) (w := ⟨2,1,12,8,1⟩)
  all_goals decide +kernel

theorem splitNorms :
    (3:ℤ)^5+7 = 5^3*2 ∧ (-7:ℤ)^5+7*6^5 = 5^3*7*43 ∧
    (-1:ℤ)^5+7*8^5 = 5^4*367 ∧
    ((2:ℕ)^4%25, (7*43:ℕ)^4%25, (367:ℕ)^4%25) = (16,1,21) := by
  decide +kernel

theorem splitLogs :
    (∀ v, fieldLog 5 ⟨2,1,4,4,1⟩ v ↔ v = 4) ∧
    (∀ v, fieldLog 5 ⟨7,0,4,0,0⟩ v ↔ v = 0) ∧
    (∀ v, fieldLog 5 ⟨43,6,4,4,0⟩ v ↔ v = 4) ∧
    (∀ v, fieldLog 5 ⟨367,321,4,2,0⟩ v ↔ v = 2) := by
  refine ⟨fieldLog_iff (A := 1) ?_ ?_ ?_ ?_,fieldLog_iff (A := 0) ?_ ?_ ?_ ?_,
    fieldLog_iff (A := 36) ?_ ?_ ?_ ?_,fieldLog_iff (A := 360) ?_ ?_ ?_ ?_⟩
  all_goals decide +kernel

theorem splitInterpolation (T : ℤ) :
    let u := 2*(T+12)
    let v := 4-u
    u+v-3 = 1 ∧ u*3+v*3-3*4 = 0 ∧
    u*3-3*4 ≡ T [ZMOD 5] ∧ u+4*v-3*2 ≡ 3-T [ZMOD 5] := by
  dsimp only
  refine ⟨by omega,by omega,?_,?_⟩ <;> unfold Int.ModEq <;> omega

#print axioms certify
#print axioms quintic
#print axioms septic
#print axioms eleventh
#print axioms thirteenThree
#print axioms thirteenFive
#print axioms splitNorms
#print axioms splitLogs
#print axioms splitInterpolation
end SignedNormTest
