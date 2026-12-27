import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

def binaryPower (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, k => ((binaryPower a p d (k/2))^2 * a^(k%2)) % p

theorem binaryPower_spec (a p d k : ℕ) (h : k < 2^d) :
    (binaryPower a p d k : ZMod p) = (a : ZMod p)^k := by
  induction d generalizing k with
  | zero =>
    rw [pow_zero] at h
    rw [binaryPower, Nat.cast_one, show k = 0 by omega, pow_zero]
  | succ d ih =>
    rw [pow_succ] at h
    have e := ih (k/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h)
    rw [binaryPower, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, e,
      ← pow_mul, ← pow_add, mul_comm (k/2), add_comm, Nat.mod_add_div]

def residueRun (p : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => residueRun p n && (binaryPower (n+1) p 26 (p/2) == 1)

def firstFailure (p r : ℕ) : Bool :=
  residueRun p (r-1) && (binaryPower r p 26 (p/2) == p-1)

theorem residueRun_sound {p r : ℕ} (hr : residueRun p r = true)
    {m : ℕ} (hm : 0 < m) (h : m ≤ r) : binaryPower m p 26 (p/2) = 1 := by
  induction r with
  | zero => omega
  | succ n ih =>
    rw [residueRun, Bool.and_eq_true, beq_iff_eq] at hr
    rcases h.eq_or_lt with e | e
    · exact e.symm ▸ hr.2
    exact ih hr.1 (Nat.le_of_lt_succ e)

def leastWitness (p r : ℕ) : Prop :=
  ∃ hp : Fact p.Prime, @legendreSym p hp r = -1 ∧
    ∀ m : ℕ, 0 < m → m < r → @legendreSym p hp m = 1

theorem firstFailure_sound {p r : ℕ} (hp : p.Prime) (h : 2 < p) (h1 : p/2 < 2^26)
    (hr : r < p) (ht : 0 < r) (hc : firstFailure p r = true) : leastWitness p r := by
  let H : Fact p.Prime := ⟨hp⟩
  have hz (m : ℕ) (hm : 0 < m) (hl : m ≤ r) : (m : ZMod p) ≠ 0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt hm (hl.trans_lt hr)) ((ZMod.natCast_eq_zero_iff m p).mp e)
  rw [firstFailure, Bool.and_eq_true, beq_iff_eq] at hc
  refine ⟨H,(legendreSym.eq_neg_one_iff' p).mpr ?_,?_⟩
  · rw [ZMod.euler_criterion p (hz r ht le_rfl), ← binaryPower_spec r p 26 _ h1, hc.2]
    intro e
    have ha := congrArg ZMod.val e
    let : Fact (1 < p) := ⟨hp.one_lt⟩
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at ha
    omega
  · intro m hm hmr
    rw [legendreSym.eq_one_iff' p (hz m hm hmr.le), ZMod.euler_criterion p (hz m hm hmr.le),
      ← binaryPower_spec m p 26 _ h1, residueRun_sound hc.1 hm (by omega), Nat.cast_one]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem first_forty_three : leastWitness 366791 43 := by
  apply firstFailure_sound (by norm_num) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem first_sixty_one : leastWitness 36415991 61 := by
  apply firstFailure_sound (by norm_num) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem first_forty_one : leastWitness 701399 41 := by
  apply firstFailure_sound (by norm_num) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem first_forty_seven : leastWitness 3818929 47 := by
  apply firstFailure_sound (by norm_num) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem first_fifty_three : leastWitness 9257329 53 := by
  apply firstFailure_sound (by norm_num) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem first_fifty_nine : leastWitness 22000801 59 := by
  apply firstFailure_sound (by norm_num) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem first_sixty_seven : leastWitness 48473881 67 := by
  apply firstFailure_sound (by norm_num) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem first_eighty_three : leastWitness 131486759 83 := by
  apply firstFailure_sound (by norm_num) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

end EffectiveCharacterSumsAndLinnik
