module

public import MumfordTateCycleLifting.MtlSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

inductive Sign where
  | positive | negative | unpaired
  deriving DecidableEq

def Sign.times (a b : Sign) : Sign :=
  match a, b with
  | .unpaired, _ | _, .unpaired => .unpaired
  | .positive, t | t, .positive => t
  | .negative, .negative => .positive

def tensorSign (a : Sign) : ℕ → Sign
  | 0 => .positive
  | n + 1 => a.times (tensorSign a n)

theorem alternating_copies (a : Sign) (n : ℕ) :
    tensorSign a n = .negative ↔ a = .negative ∧ Odd n := by
  cases a with
  | positive =>
    induction n with
    | zero => simp [tensorSign]
    | succ n ih => rw [tensorSign]
                   generalize tensorSign Sign.positive n = x at *
                   cases x <;> simp [Sign.times] at ih ⊢
  | unpaired =>
    cases n <;> simp [tensorSign, Sign.times]
  | negative =>
    have h : ∀ k, tensorSign .negative k =
        if k % 2 = 1 then .negative else .positive := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [tensorSign, ih]
        split_ifs <;> first | rfl | omega
    rw [h]
    simp [Nat.odd_iff]

inductive Factor where
  | standardC (r : ℕ)
  | standardD (r : ℕ)
  | exterior (n k : ℕ)
  | spinB (r : ℕ)
  | halfD (r : ℕ)
  deriving DecidableEq

def dimension : Factor → ℕ
  | .standardC r | .standardD r => 2 * r
  | .exterior n k => n.choose k
  | .spinB r => 2 ^ r
  | .halfD r => 2 ^ (r-1)

def polarization : Factor → Sign
  | .standardC _ => .negative
  | .standardD _ => .positive
  | .exterior n k =>
    if n ≠ 2 * k then .unpaired else if k % 2 = 1 then .negative else .positive
  | .spinB r => if r % 4 = 1 ∨ r % 4 = 2 then .negative else .positive
  | .halfD r => if r % 4 = 2 then .negative else if r % 2 = 0 then .positive else .unpaired

/-- These low ranks give the standard symplectic module as well. -/
def standard : Factor → Prop
  | .standardC _ => True
  | .spinB r => r = 1 ∨ r = 2
  | .exterior n k => n = 2 ∧ k = 1
  | _ => False

def admissible : Factor → Prop
  | .standardC r | .spinB r => 0 < r
  | .standardD r | .halfD r => 3 ≤ r
  | .exterior n k => 0 < k ∧ k < n

theorem spin_exception {g r : ℕ} (h : 2 * g = 2 ^ r) (hr : 2 < r)
    (hp : r % 4 = 1 ∨ r % 4 = 2) : PinkException g := by
  rcases hp with hp | hp
  · exact ⟨r, by omega, Nat.odd_iff.mpr (by omega), .inl ⟨2, h⟩⟩
  · refine ⟨r / 2, by omega, Nat.odd_iff.mpr (by omega), .inl ⟨4, ?_⟩⟩
    calc
      2 * g = 2 ^ r := h
      _ = 2 ^ (2 * (r / 2)) := by congr 1; omega
      _ = 4 ^ (r / 2) := Nat.pow_mul _ _ _

theorem simple_elimination {g : ℕ} (f : Factor) (hf : admissible f)
    (hp : polarization f = .negative) (hd : 2 * g = dimension f) :
    standard f ∨ PinkException g := by
  cases f with
  | standardC => exact .inl trivial
  | standardD => contradiction
  | exterior n k =>
    simp only [polarization] at hp
    split_ifs at hp with hn hk
    have e := not_not.mp hn
    subst n
    by_cases h1 : k = 1
    · exact .inl ⟨by omega, h1⟩
    · change 0 < k ∧ k < 2 * k at hf
      exact .inr ⟨k, by omega, Nat.odd_iff.mpr hk, .inr hd⟩
  | spinB r =>
    by_cases h : 2 < r
    · simp [polarization] at hp
      exact .inr (spin_exception hd h (by tauto))
    · change 0 < r at hf
      exact .inl (show r = 1 ∨ r = 2 by omega)
  | halfD r =>
    change 3 ≤ r at hf
    simp only [polarization] at hp
    split_ifs at hp with h
    exact .inr (spin_exception (r := r-1) hd (by omega) (.inl (by omega)))

/-- Arithmetic conclusion after the isotypy reduction. It does not assume
that the individual weak factors over a local field are all isomorphic. -/
theorem strong_elimination {g m : ℕ} (f : Factor) (hf : admissible f)
    (hp : tensorSign (polarization f) m = .negative)
    (hd : 2 * g = dimension f ^ m) (hs : ¬ PinkException g) :
    m = 1 ∧ standard f := by
  obtain ⟨ha, ho⟩ := (alternating_copies _ _).mp hp
  have hm : m = 1 := by
    by_contra h
    have hh := Nat.odd_iff.mp ho
    exact hs ⟨m, by omega, ho, .inl ⟨dimension f, hd⟩⟩
  rw [hm, pow_one] at hd
  exact ⟨hm, (simple_elimination f hf ha hd).resolve_right hs⟩

theorem weak_mix_eight :
    dimension (.standardC 1) * dimension (.spinB 3) = 2 * 8 ∧
    (polarization (.standardC 1)).times (polarization (.spinB 3)) = .negative ∧
    ¬ PinkException 8 :=
  ⟨rfl, rfl, eight_clear⟩

theorem signs_at_thresholds :
    dimension (.spinB 4) = 16 ∧ polarization (.spinB 4) = .positive ∧
    dimension (.halfD 5) = 16 ∧ polarization (.halfD 5) = .unpaired ∧
    dimension (.exterior 6 3) = 20 ∧ polarization (.exterior 6 3) = .negative ∧
    dimension (.spinB 5) = 32 ∧ polarization (.spinB 5) = .negative ∧
    dimension (.halfD 6) = 32 ∧ polarization (.halfD 6) = .negative ∧
    dimension (.spinB 6) = 64 ∧ polarization (.spinB 6) = .negative ∧
    dimension (.exterior 8 4) = 70 ∧ polarization (.exterior 8 4) = .positive := by decide

end MumfordTateCycleLifting
