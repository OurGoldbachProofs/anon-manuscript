module

public import MumfordTateCycleLifting.MtlFactors
public import MumfordTateCycleLifting.MtlSixth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace MumfordTateCycleLifting

def Fits (f : Factor) (m : ℕ) : Shape → Prop
  | .symp => standard f ∧ m = 1
  | .triple2 => standard f ∧ dimension f = 2 ∧ m = 3
  | .triple4 => standard f ∧ dimension f = 4 ∧ m = 3
  | .triple6 => standard f ∧ dimension f = 6 ∧ m = 3
  | .quint => standard f ∧ dimension f = 2 ∧ m = 5
  | .sept => standard f ∧ dimension f = 2 ∧ m = 7
  | .wedge3 => f = .exterior 6 3 ∧ m = 1
  | .wedge5 => f = .exterior 10 5 ∧ m = 1
  | .b5 => f = .spinB 5 ∧ m = 1
  | .b6 => f = .spinB 6 ∧ m = 1
  | .d6 => f = .halfD 6 ∧ m = 1

theorem single_catalogue (f : Factor) (hf : admissible f)
    (hp : polarization f = .negative) (hd : dimension f ≤ 256) :
    standard f ∨ (20 ≤ dimension f ∧ ∃ t, Fits f 1 t) := by
  cases f with
  | standardC => exact .inl trivial
  | standardD => contradiction
  | exterior n k =>
    simp only [polarization] at hp
    split_ifs at hp with hn hk
    have e := not_not.mp hn
    subst n
    change Nat.centralBinom k ≤ 256 at hd
    have hl : k < 6 := by
      by_contra! h
      have h1 := Nat.centralBinom_strictMono.monotone h
      have h2 : Nat.centralBinom 6 = 924 := by decide
      omega
    have h : k = 1 ∨ k = 3 ∨ k = 5 := by omega
    rcases h with rfl | rfl | rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨by decide, .wedge3, rfl, rfl⟩
    · exact .inr ⟨by decide, .wedge5, rfl, rfl⟩
  | spinB r =>
    simp only [polarization] at hp
    split_ifs at hp with h
    change 2 ^ r ≤ 256 at hd
    have hr : r < 9 := by
      by_contra! hb
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) hb
      omega
    have he : r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 6 := by omega
    rcases he with rfl | rfl | rfl | rfl
    · exact .inl (.inl rfl)
    · exact .inl (.inr rfl)
    · exact .inr ⟨by decide, .b5, rfl, rfl⟩
    · exact .inr ⟨by decide, .b6, rfl, rfl⟩
  | halfD r =>
    change 3 ≤ r at hf
    simp only [polarization] at hp
    split_ifs at hp with h
    change 2 ^ (r-1) ≤ 256 at hd
    have hr : r - 1 < 9 := by
      by_contra! hb
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) hb
      omega
    have he : r = 6 := by omega
    subst r
    exact .inr ⟨by decide, .d6, rfl, rfl⟩

theorem isotypic_catalogue {g m : ℕ} (lo : 4 ≤ g) (hi : g ≤ 128) (f : Factor)
    (hf : admissible f) (hp : tensorSign (polarization f) m = .negative)
    (hd : 2*g = dimension f ^ m) : ∃ t, Fits f m t := by
  obtain ⟨hneg,ho⟩ := (alternating_copies _ _).mp hp
  have hodd := Nat.odd_iff.mp ho
  have hn := Nat.le_self_pow (n := m) (by omega) (dimension f)
  have hc := single_catalogue f hf hneg (by omega)
  by_cases hm : m = 1
  · subst m
    exact hc.elim (fun h => ⟨.symp,h,rfl⟩) And.right
  obtain ⟨ha, hb, hk⟩ := power_cut (by omega) hd (by omega) ho
  have h7 : dimension f < 7 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    omega
  have h9 : m < 9 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hs := hc.resolve_right fun h => by omega
  have hE : Even (dimension f) :=
    (Nat.even_pow.mp (show Even (dimension f ^ m) by rw [← hd]; exact ⟨g,by omega⟩)).1
  rw [Nat.even_iff] at hE
  have hcases : m = 3 ∨ m = 5 ∨ m = 7 := by omega
  have hdim : dimension f = 2 ∨ dimension f = 4 ∨ dimension f = 6 := by omega
  rcases hcases with rfl | rfl | rfl
  · rcases hdim with h | h | h
    · exact ⟨.triple2, hs,h,rfl⟩
    · exact ⟨.triple4, hs,h,rfl⟩
    · exact ⟨.triple6, hs,h,rfl⟩
  · rcases hdim with h | h | h
    · exact ⟨.quint, hs,h,rfl⟩
    · rw [h] at hd
      omega
    · rw [h] at hd
      omega
  · rcases hdim with h | h | h
    · exact ⟨.sept, hs,h,rfl⟩
    · rw [h] at hd
      omega
    · rw [h] at hd
      omega

end MumfordTateCycleLifting
