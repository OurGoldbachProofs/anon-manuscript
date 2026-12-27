import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveDiscriminantsAndMalle.ReducedForms

def one : List Nat := [3, 4, 7, 8, 11, 19, 43, 67, 163]

def two : List Nat :=
  [15, 20, 24, 35, 40, 51, 52, 88, 91, 115, 123, 148, 187, 232, 235, 267, 403, 427]

/-- The two signs are distinct precisely away from the three boundaries. -/
def signs (d a b : Nat) : Nat :=
  let k := d + b * b
  if k % (4 * a) == 0 && 4 * a * a ≤ k then
    if 0 < b && b < a && 4 * a * a < k then 2 else 1
  else 0

def row (d a : Nat) : Nat → Nat
  | 0 => signs d a 0
  | b + 1 => row d a b + signs d a (b + 1)

def rows (d a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if 3 * a * a ≤ d then row d a a + rows d (a + 1) k else 0

/-- Count of reduced triples. For fundamental discriminants all are primitive. -/
def count (d : Nat) : Nat := rows d 1 d

def reaches (d a : Nat) : Nat → Nat → Bool
  | 0, t => t == 0
  | k + 1, t =>
    if t == 0 then true else
      if 3 * a * a ≤ d then reaches d (a + 1) k (t - row d a a) else false

theorem reaches_iff (d a k t : Nat) : reaches d a k t = true ↔ t ≤ rows d a k := by
  induction k generalizing a t with
  | zero => simp [reaches, rows]
  | succ k ih =>
    by_cases ht : t = 0
    · simp [ht, reaches]
    by_cases h : 3 * a * a ≤ d
    · simp [reaches, rows, ht, h, ih]
      omega
    · simp [reaches, rows, ht, h]

/-- Cheap necessary local conditions. No sufficiency is used. -/
def possible (d : Nat) : Bool :=
  (d % 4 == 3 || d % 16 == 4 || d % 16 == 8) && !(d % 9 == 0)

def check (d : Nat) : Bool :=
  if possible d then
    if d ≤ 427 then
      if one.contains d then count d == 1 && !(two.contains d)
      else if two.contains d then count d == 2 else reaches d 1 d 3
    else reaches d 1 d 3
  else true

def scan (s : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => check (s + k) && scan s k

theorem from_scan (s n d : Nat) (hn : scan s n = true) (lo : s ≤ d) (hi : d < s+n) :
    check d = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp hn
    by_cases e : d = s+n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

def squareTest (n : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => !(n % ((k+2)*(k+2)) == 0) && squareTest n k

def base (d : Nat) : Nat := if d % 4 = 3 then d else d / 4

def fundamental (d : Nat) : Prop :=
  (d % 4 = 3 ∨ d % 16 = 4 ∨ d % 16 = 8) ∧ ∀ x, 2 ≤ x → base d % (x*x) ≠ 0

theorem squareTest_sound (n k : Nat) (h : squareTest n k = true)
    (x : Nat) (hx : 2 ≤ x) (hk : x ≤ k+1) : n % (x*x) ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h' := Bool.and_eq_true_iff.mp h
    by_cases he : x = k+2
    · simpa [he] using h'.1
    exact ih h'.2 (by omega)

theorem valid_moduli (d : Nat) (h : fundamental d) : possible d = true := by
  have e := h.2 3 (by decide)
  have m := h.1
  simp only [base] at e
  simp [possible, m, or_assoc]
  split at e <;> omega

theorem listed (d : Nat) (h : d ∈ one ∨ d ∈ two) :
    fundamental d ∧ d ≤ 427 := by
  have hall : (one ++ two).all (fun n =>
      possible n && squareTest (base n) (base n) && n ≤ 427) = true := by decide +kernel
  have hd := List.all_eq_true.mp hall d (List.mem_append.mpr h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have hv := hd.1.1
  simp [possible, or_assoc] at hv
  refine ⟨⟨hv.1, ?_⟩, hd.2⟩
  intro x hx
  by_cases hc : x ≤ base d + 1
  · exact squareTest_sound _ _ hd.1.2 _ hx hc
  have hb : 0 < base d := by unfold base; split <;> omega
  have lt : base d < x*x := by
    have := Nat.mul_le_mul_left x (show 1 ≤ x by omega)
    omega
  rw [Nat.mod_eq_of_lt lt]
  omega

theorem check_sound (d : Nat) (hw : check d = true) (hf : fundamental d) :
    (count d = 1 ↔ d ∈ one) ∧ (count d = 2 ↔ d ∈ two) ∧
      (d ∉ one → d ∉ two → 3 ≤ count d) := by
  simp only [check, valid_moduli d hf, ↓reduceIte, List.contains_iff_mem] at hw
  by_cases ha : d ∈ one
  · have hb := (listed d (.inl ha)).2
    simp [hb, ha] at hw
    simp [ha, hw.1, hw.2]
  by_cases hb : d ∈ two
  · have hc := (listed d (.inr hb)).2
    simp [hc, ha, hb] at hw
    simp [ha, hb, hw]
  have ht : 3 ≤ count d := by
    apply (reaches_iff d 1 d 3).mp
    simpa [ha, hb] using hw
  simp [ha, hb, ht]
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem low : scan 0 428 = true := by decide +kernel
theorem middle : scan 428 512 = true := by decide +kernel
theorem high : scan 940 461 = true := by decide +kernel

theorem classify (d : Nat) (hf : fundamental d) (hd : d ≤ 1400) :
    (count d = 1 ↔ d ∈ one) ∧ (count d = 2 ↔ d ∈ two) ∧
      (d ∉ one → d ∉ two → 3 ≤ count d) := by
  apply check_sound d _ hf
  by_cases hl : d < 428
  · exact from_scan _ _ _ low (by omega) (by omega)
  by_cases hm : d < 940
  · exact from_scan _ _ _ middle (by omega) (by omega)
  exact from_scan _ _ _ high (by omega) (by omega)

theorem lists_and_exclusions :
    one.length = 9 ∧ two.length = 18 ∧ one.Nodup ∧ two.Nodup ∧
      [12, 16, 27, 28].all (fun n => !(possible n)) = true := by decide +kernel

end EffectiveDiscriminantsAndMalle.ReducedForms

#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.reaches_iff
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.from_scan
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.squareTest_sound
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.valid_moduli
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.listed
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.check_sound
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.low
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.middle
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.high
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.classify
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.lists_and_exclusions
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.one
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.two
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.signs
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.row
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.rows
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.count
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.reaches
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.possible
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.check
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.scan
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.squareTest
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.base
#print axioms EffectiveDiscriminantsAndMalle.ReducedForms.fundamental
