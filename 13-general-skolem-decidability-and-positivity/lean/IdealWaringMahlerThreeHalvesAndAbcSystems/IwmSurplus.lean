module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmRange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem digit_mod {k q r t : ℕ} (hk : 2 ≤ k) (hd : 3^k = 2^k*q + r)
    (h : q + r + 1 = 2^k + t) : 3^k % (2^k-1) = t % (2^k-1) := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have ha : 3^k = t + (2^k-1)*(q+1) := by
    rw [mul_add, mul_one, Nat.sub_mul, one_mul]
    have hq : q ≤ 2^k*q := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  rw [ha,Nat.add_mul_mod_self_left]

theorem two_residue {k : ℕ} (hk : 2 ≤ k) :
    (2^k - 1) % 4 = 3 ∧ (2^k - 1) % 2 = 1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]
  have hf : 0 < 2^l := by positivity
  omega

theorem odd_character {k : ℕ} (hk : 2 ≤ k) (ho : Odd k) :
    jacobiSym (3^k) (2^k-1) = -1 ∧ jacobiSym 2 (2^k-1) = 1 := by
  have h4 := (two_residue hk).1
  have h8 : (2^k-1) % 8 = 7 := by
    have h3 : 3 ≤ k := by obtain ⟨a,h⟩ := ho; omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [pow_add]
    have hf : 0 < 2^l := by positivity
    omega
  have h3 : (2^k-1)%3 = 1 := by
    obtain ⟨a,rfl⟩ := ho
    rw [pow_succ,pow_mul]
    have ht : (2^2)^a % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have hf : 0 < (2^2)^a := by positivity
    omega
  constructor
  · have hj : jacobiSym 3 (2^k-1) = -1 := by
      have hr := jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3%4 = 3) h4
      rw [jacobiSym.mod_left (↑(2^k-1:ℕ)) 3] at hr
      rw [show (↑(2^k-1:ℕ):ℤ) % (↑(3:ℕ):ℤ) = 1 by exact_mod_cast h3] at hr
      simpa [jacobiSym.one_left] using hr
    rw [jacobiSym.pow_left,hj,ho.neg_one_pow]
  · have hm := jacobiSym.mod_right 2 (Nat.odd_iff.mpr (two_residue hk).2)
    norm_num at hm
    rw [hm,h8]
    norm_num

theorem even_character {k t : ℕ} (hk : 2 ≤ k) (he : Even k)
    (hm : 3^k % (2^k-1) = t % (2^k-1)) : 3 ∣ t := by
  have hd : 3 ∣ 2^k-1 := by
    obtain ⟨l,hl⟩ := he
    rw [hl,← two_mul,pow_mul]
    have ha : (2^2)^l % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have hp : 0 < (2^2)^l := by positivity
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 3 ∣ 3^k := dvd_pow_self _ (by omega)
  have heq : 3^k ≡ t [MOD 3] := (show 3^k ≡ t [MOD 2^k-1] from hm).of_dvd hd
  exact Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm (show 3^k % 3 = t % 3 from heq)) (Nat.mod_eq_zero_of_dvd h3))

theorem excess_restriction {k t : ℕ} (hk : 2 ≤ k)
    (h : 3^k % 2^k + quo 3 2 k + 1 = 2^k + t) :
    (Even k ∧ 3 ∣ t) ∨
      (Odd k ∧ jacobiSym t (2^k-1) = -1 ∧ jacobiSym 2 (2^k-1) = 1) := by
  have hm := digit_mod (q := quo 3 2 k) (r := 3^k % 2^k) (t := t) hk
    (by unfold quo; rw [add_comm, Nat.mod_add_div]) (by omega)
  rcases Nat.even_or_odd k with he|ho
  · exact Or.inl ⟨he,even_character hk he hm⟩
  have j : jacobiSym (3^k) (2^k-1) = jacobiSym t (2^k-1) :=
    jacobiSym.mod_left' (by exact_mod_cast hm)
  exact Or.inr ⟨ho,j.symm.trans (odd_character hk ho).1,(odd_character hk ho).2⟩

theorem forbidden_excess {k a m : ℕ} (hk : 2 ≤ k) (h3 : ¬ 3 ∣ m) :
    3^k % 2^k + quo 3 2 k + 1 ≠ 2^k + 2^a*m^2 := by
  intro h
  rcases excess_restriction hk h with ⟨_,ht⟩|⟨_,hj,h2⟩
  · rcases Nat.prime_three.dvd_mul.mp ht with h'|h'
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h')
    · exact h3 (Nat.prime_three.dvd_of_dvd_pow h')
  push_cast at hj
  rw [jacobiSym.mul_left,jacobiSym.pow_left,h2,one_pow,one_mul,jacobiSym.pow_left] at hj
  have := sq_nonneg (jacobiSym m (2^k-1))
  omega

theorem no_bare_equality {k : ℕ} (hk : 2 ≤ k) :
    3^k % 2^k + quo 3 2 k ≠ 2^k := by
  simpa using (forbidden_excess (a := 0) (m := 1) hk (by decide))

theorem no_unit_surplus {k : ℕ} (hk : 2 ≤ k) :
    3^k % 2^k + quo 3 2 k ≠ 2^k + 1 := by
  have ht := forbidden_excess (a := 1) (m := 1) hk (by decide)
  norm_num at ht
  omega

theorem no_unit_deficit {k : ℕ} (hk : 3 ≤ k) :
    3^k % 2^k + quo 3 2 k + 1 ≠ 2^k := by
  intro h
  have hm := digit_mod (q := quo 3 2 k) (r := 3^k % 2^k) (t := 0)
    (by omega : 2 ≤ k) (by unfold quo; rw [add_comm,Nat.mod_add_div]) (by omega)
  rw [Nat.zero_mod] at hm
  obtain ⟨l,hle,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero hm)
  have hf : (2^k-1) % 8 = 7 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    have hp : 0 < 2^m := by positivity
    omega
  have hl : 3^l % 8 = 1 ∨ 3^l % 8 = 3 := by
    clear he hle
    induction l with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with hi|hi <;> rw [hi] <;> decide
  omega

theorem strengthened_criterion {k : ℕ} (hk : 3 ≤ k) :
    Good 3 2 k ↔ 3^k % 2^k + quo 3 2 k + 2 ≤ 2^k := by
  have := no_unit_deficit hk
  have := no_bare_equality (by omega : 2 ≤ k)
  unfold Good
  omega

theorem interior_exception : ¬ Good 8 3 1 := by unfold Good quo; decide

theorem supercritical_failure {u v k : ℕ} (hv : 0 < v) (hu : v^2 < u) (hk : 1 ≤ k) :
    ¬ Good u v k := by
  rcases eq_or_lt_of_le hk with he | h
  · subst k
    unfold Good quo
    simp only [pow_one]
    intro hc
    have h1 := Nat.mul_le_mul_right v hc
    rw [add_mul,← sq] at h1
    have h2 := Nat.mul_le_mul_left (u%v) (show 1 ≤ v from hv)
    have h3 := Nat.mod_add_div u v
    rw [mul_one] at h2
    rw [mul_comm (u/v) v] at h1
    omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k from h)
  apply beyond_boundary hv hu
  have hp : v^(2+l) ≤ (v^2)^(l+1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hv (by omega)
  have hr := Nat.mul_le_mul_right ((v^2)^(l+1)) hu
  have ha := Nat.pow_le_pow_left hu.le (l+1)
  have hb := Nat.mul_le_mul_left u ha
  rw [show 2+l = l+1+1 by omega,pow_succ' u (l+1),pow_succ' (v^2) (l+1)]
  rw [show 2+l = l+1+1 by omega] at hp
  rw [Nat.succ_mul] at hr
  omega

end Iwm
