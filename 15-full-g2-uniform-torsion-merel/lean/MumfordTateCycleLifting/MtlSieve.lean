module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

/-- Dimension variable is g, the representation has dimension 2g.
This records failure of a sufficient criterion, never failure of comparison. -/
def PinkException (g : ℕ) : Prop :=
  ∃ k : ℕ, 1 < k ∧ Odd k ∧ ((∃ a : ℕ, 2 * g = a ^ k) ∨ 2 * g = Nat.centralBinom k)

theorem odd_central_four {k : ℕ} (hk : 1 < k) (ho : Odd k) :
    4 ∣ Nat.centralBinom k := by
  have hc : Nat.Coprime 4 k := (Nat.coprime_two_left.mpr ho).pow_left 2
  apply hc.dvd_of_dvd_mul_left
  cases k with
  | zero => omega
  | succ n =>
    rw [Nat.succ_mul_centralBinom_succ]
    obtain ⟨b, hb⟩ := Nat.two_dvd_centralBinom_of_one_le (n := n) (by omega)
    exact ⟨(2 * n + 1) * b, by rw [hb]; ring⟩

theorem exception_even {g : ℕ} (h : PinkException g) : Even g := by
  obtain ⟨k, hk, ho, h | h⟩ := h
  have hu : 4 ∣ 2 * g := by
    obtain ⟨a, ha⟩ := h
    have he : Even (a ^ k) := by rw [← ha]; exact ⟨g, by omega⟩
    obtain ⟨b, hb⟩ := (Nat.even_pow.mp he).1
    rw [ha, hb, ← two_mul, mul_pow]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ k by omega)) _
  · obtain ⟨d, hd⟩ := hu
    exact ⟨d, by omega⟩
  · have hu := odd_central_four hk ho
    rw [← h] at hu
    obtain ⟨d, hd⟩ := hu
    exact ⟨d, by omega⟩

theorem odd_clear {g : ℕ} (h : Odd g) : ¬ PinkException g :=
  fun e => Nat.not_even_iff_odd.mpr h (exception_even e)

/-- The exponent bound and base bound depend only on the size of 2g. -/
theorem power_cut {n a k : ℕ} (hn : 2 ≤ n) (he : n = a ^ k)
    (hk : 1 < k) (ho : Odd k) :
    2 ≤ a ∧ a ^ 3 ≤ n ∧ 2 ^ k ≤ n := by
  have ha : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp [show k ≠ 0 by omega] at he <;> omega
  have hu := Nat.odd_iff.mp ho
  rw [he]
  exact ⟨ha, Nat.pow_le_pow_right (by omega) (by omega), Nat.pow_le_pow_left ha _⟩

theorem pink_through_128 {g : ℕ} (hg : 1 ≤ g) (hg' : g ≤ 128) :
    PinkException g ↔ g = 4 ∨ g = 10 ∨ g = 16 ∨ g = 32 ∨ g = 64 ∨ g = 108 ∨ g = 126 := by
  constructor
  · rintro ⟨k, hk, ho, h | h⟩
    · obtain ⟨a, ha⟩ := h
      obtain ⟨ha1, ha2, hk1⟩ := power_cut (by omega) ha hk ho
      have hak : a < 7 := by
        by_contra! hh
        have : 7 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hh _
        omega
      have hkk : k < 9 := by
        by_contra! hh
        have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hh
        omega
      have hu := Nat.odd_iff.mp ho
      have hke : k = 3 ∨ k = 5 ∨ k = 7 := by omega
      rcases hke with rfl | rfl | rfl <;> interval_cases a <;> norm_num at ha <;> omega
    · have hk1 : k < 6 := by
        by_contra! hh
        have hu := Nat.centralBinom_strictMono.monotone hh
        have hl : Nat.centralBinom 6 = 924 := by decide
        omega
      have hu := Nat.odd_iff.mp ho
      have hke : k = 3 ∨ k = 5 := by omega
      have h3 : Nat.centralBinom 3 = 20 := by decide
      have h5 : Nat.centralBinom 5 = 252 := by decide
      rcases hke with rfl | rfl <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨3, by decide, by decide, .inl ⟨2, rfl⟩⟩
    · exact ⟨3, by decide, by decide, .inr (by decide)⟩
    · exact ⟨5, by decide, by decide, .inl ⟨2, rfl⟩⟩
    · exact ⟨3, by decide, by decide, .inl ⟨4, rfl⟩⟩
    · exact ⟨7, by decide, by decide, .inl ⟨2, rfl⟩⟩
    · exact ⟨3, by decide, by decide, .inl ⟨6, rfl⟩⟩
    · exact ⟨5, by decide, by decide, .inr (by decide)⟩

theorem pink_5_to_64 {g : ℕ} (lo : 5 ≤ g) (hi : g ≤ 64) :
    PinkException g ↔ g = 10 ∨ g = 16 ∨ g = 32 ∨ g = 64 := by
  rw [pink_through_128 (by omega) (by omega)]
  omega

theorem eight_clear : ¬ PinkException 8 := by
  rw [pink_5_to_64 (by decide) (by decide)]
  decide

theorem prime_clear {p : ℕ} (hp : p.Prime) : ¬ PinkException p := by
  rcases hp.eq_two_or_odd with h | h
  · subst p
    rw [pink_through_128 (by decide) (by decide)]
    decide
  · exact odd_clear (Nat.odd_iff.mpr h)

theorem cubic_family (a : ℕ) : PinkException (4 * a ^ 3) :=
  ⟨3, by decide, by decide, .inl ⟨2 * a, by ring⟩⟩

/-- Orthogonal central exterior obstruction in the odd relative dimension
test. This is a different list from the symplectic one. -/
def ThirdException (h : ℕ) : Prop :=
  ∃ m : ℕ, 2 * h = Nat.centralBinom (2 ^ (m + 1))

theorem third_through_128 {h : ℕ} (hh : h ≤ 128) :
    ThirdException h ↔ h = 3 ∨ h = 35 := by
  constructor
  · rintro ⟨m, hm⟩
    have hu : m < 2 := by
      by_contra! h2
      have h3 : 6 ≤ 2 ^ (m + 1) :=
        (show 6 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have he := Nat.centralBinom_strictMono.monotone h3
      have hl : Nat.centralBinom 6 = 924 := by decide
      omega
    interval_cases m
    · rw [show Nat.centralBinom (2 ^ (0 + 1)) = 6 by decide] at hm
      omega
    · rw [show Nat.centralBinom (2 ^ (1 + 1)) = 70 by decide] at hm
      omega
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

inductive Albert where
  | I | II | III | IV
  deriving DecidableEq

/-- e is the full centre degree, d the Schur index. -/
def Relative (t : Albert) (g e d h : ℕ) : Prop :=
  0 < e ∧ 0 < d ∧ 0 < h ∧
  match t with
  | .I => d = 1 ∧ g = e * h
  | .II | .III => d = 2 ∧ g = 2 * e * h
  | .IV => Even e ∧ 2 * g = d * e * h

theorem relative_unique (t : Albert) {g e d h k : ℕ}
    (a : Relative t g e d h) (b : Relative t g e d k) : h = k := by
  obtain ⟨he, hd, _, ha⟩ := a
  obtain ⟨_, _, _, hb⟩ := b
  cases t <;> simp only at ha hb <;>
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (ha.2.symm.trans hb.2)

theorem type_four_scale {g d h f : ℕ} (a : Relative .IV g (2 * f) d h) :
    g = d * f * h := by
  have e : 2 * g = d * (2 * f) * h := a.2.2.2.2
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [e]
  ring

end MumfordTateCycleLifting
