module
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Convert

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmNested

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem safe_div {y : ℝ} (hy : 0 ≤ y) (hs : Safe y) {r : ℕ} (hr : 0 < r) (hr' : r ≤ 3) :
    Int.fract (y / (r:ℝ)) ≤ 149/150 := by
  let k := ⌊y / (r:ℝ)⌋₊
  have h : y < (↑(r*(k+1):ℕ):ℝ) := by
    have ht := (div_lt_iff₀ (by positivity : 0 < (r:ℝ))).mp (Nat.lt_floor_add_one (y/(r:ℝ)))
    push_cast
    unfold k
    linarith
  have hh := hs _ h
  push_cast at hh
  have hr'' : (r:ℝ) ≤ 3 := by exact_mod_cast hr'
  unfold Int.fract
  rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ y/(r:ℝ)), Int.cast_natCast,
    sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  unfold k at hh
  linarith

theorem avoid_enumeration (f : ℕ → ℝ) {t : ℝ} (ht : 149/150 < t) :
    ∃ x : ℝ, 1 ≤ x ∧ x ≤ 16/15 ∧ Window 3 2 x t ∧ ∀ n, x ≠ f n := by
  obtain ⟨y,hy⟩ := common_point f
  have hz := hy 0
  simp only [chain,pow_zero,mul_one,Cell] at hz
  have hp : 0 < y := by linarith
  have he (n : ℕ) := chain_step f n (y*(81/16)^n)
    (by rw [mul_left_comm,← pow_succ']; exact hy (n+1))
  refine ⟨y/3,by linarith,by linarith,⟨by positivity,?_⟩,?_⟩
  · intro n
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 4*(n/4) ≤ n from Nat.mul_div_le _ _)
    have hi' : i < 4 := by omega
    rw [hi, frac, orbit,pow_add,pow_mul]
    norm_num only [Nat.cast_ofNat,show ((3:ℝ)/2)^4 = 81/16 by norm_num]
    interval_cases i
    · convert (safe_div (by positivity) (he (n/4)).2.1 (r := 3) (by decide) (by decide)).trans_lt ht using 2
      push_cast
      ring
    · convert (safe_div (by positivity) (he (n/4)).2.1 (r := 2) (by decide) (by decide)).trans_lt ht using 2
      push_cast
      ring
    · convert (safe_div (by positivity) (he (n/4)).2.2.1 (r := 3) (by decide) (by decide)).trans_lt ht using 2
      push_cast
      ring
    · convert (safe_div (by positivity) (he (n/4)).2.2.1 (r := 2) (by decide) (by decide)).trans_lt ht using 2
      push_cast
      ring
  · intro n hn
    exact (he n).2.2.2 (by rw [← hn]; ring)

theorem relaxed_uncountable {t : ℝ} (ht : 149/150 < t) :
    ¬ Set.Countable {x : ℝ | 1 ≤ x ∧ x ≤ 16/15 ∧ Window 3 2 x t} := by
  intro h
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_subset_range.mp h
  obtain ⟨x,h1,h2,h3,h4⟩ := avoid_enumeration f ht
  obtain ⟨n,hn⟩ := hf (show 1 ≤ x ∧ x ≤ 16/15 ∧ Window 3 2 x t from ⟨h1,h2,h3⟩)
  exact h4 n hn.symm

end Iwm
