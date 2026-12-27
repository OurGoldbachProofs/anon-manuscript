import BergeFulkersonAndCubicMatchingSystems.BfmFourJoins

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace Profiles

/-- At a port, the three input membership bits form a number 0 through 7.
A deterministic row is an arbitrary truth table on these eight symbols. -/
def flag (x : Fin 256) (e : Nat) : Nat := (x.val >>> e) % 2

def allowed (x : Fin 256) : Prop :=
  (flag x 1 + flag x 2 + flag x 4) % 2 = 1 ∧
  (flag x 3 + flag x 4 + flag x 0) % 2 = 1 ∧
  (flag x 5 + flag x 2 + flag x 0) % 2 = 1 ∧
  (flag x 6 + flag x 1 + flag x 0) % 2 = 1 ∧
  (flag x 7 + flag x 0 + flag x 0) % 2 = 1

/-- A singleton external selection covers its opposite triangle edge.
A selection of all three covers no internal edge. -/
def localBits (x : Fin 256) (a b c : Nat) : Nat :=
  if flag x a + flag x b + flag x c = 1 then
    flag x a + 2 * flag x b + 4 * flag x c else 0

def footprint (x : Fin 256) : Nat :=
  x.val + 256 * (localBits x 1 2 4 + 8 * localBits x 3 4 0 +
    64 * localBits x 5 2 0 + 512 * localBits x 6 1 0 + 4096 * localBits x 7 0 0)

def masks : Fin 8 → Nat :=
  ![0x149096,0x90499,0x822a5,0x1449aa,0x121c3,0x128acc,0x1254f0,0xff]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem allMasks : ∀ x, allowed x → ∃ i, footprint x = masks i := by
  unfold allowed
  decide +kernel

def off (x i : Nat) := 1 - (x >>> i) % 2

def missing (x i : Nat) := off x i + off x (i+1) + off x (i+2)

/-- The first eight bit weights count external edges. The remaining
five groups count copies of the three triangle positions. -/
def loss (x : Nat) : Nat :=
  20 * off x 0 + 22 * (off x 1 + off x 2 + off x 4) +
  6 * (off x 3 + off x 5 + off x 6) + off x 7 +
  32 * missing x 8 + 12 * (missing x 11 + missing x 14 + missing x 17) +
  2 * missing x 20

def score (a b c d : Fin 256) :=
  315 - loss (footprint a ||| footprint b ||| footprint c ||| footprint d)

theorem lossBound : ∀ a b c d, 16 ≤ loss (masks a ||| masks b ||| masks c ||| masks d) := by
  decide +kernel

theorem signatureBound (a b c d : Fin 256) (ha : allowed a) (hb : allowed b)
    (hc : allowed c) (hd : allowed d) : score a b c d ≤ 299 := by
  obtain ⟨i,hi⟩ := allMasks a ha
  obtain ⟨j,hj⟩ := allMasks b hb
  obtain ⟨k,hk⟩ := allMasks c hc
  obtain ⟨l,hl⟩ := allMasks d hd
  unfold score
  rw [hi,hj,hk,hl]
  have hp := lossBound i j k l
  omega

/-- The original three matchings and the complement of the symmetric
difference of the first two attain the bound. -/
theorem sharp : allowed 170 ∧ allowed 204 ∧ allowed 240 ∧ allowed 153 ∧
    score 170 204 240 153 = 299 := by
  unfold allowed
  decide +kernel

end Profiles

end Bfm
