import Mathlib
import OddCoveringSystemsDistortion.CoverClassicTail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxRecDepth 1400
set_option maxHeartbeats 1000000

namespace OddCoveringSystemsDistortion

def classicScale : ℕ := 1000000000000

/-- The numerical upper estimate needs no converse primality test. -/
def classicSieve (p : ℕ) : Bool :=
  Nat.gcd p (if p ≤ 7 then 4 else if p ≤ 79 then 7 else 79).factorial == 1

def classicCharge (p w : ℕ) : ℕ :=
  let d := 16 * ((p - 1) * (p - 1))
  ((d + 20 * (3 * p - 1)) * w + 25 * classicScale) / d + 1

def classicTable : ℕ → ℕ
  | 0 => 403877222
  | j + 1 => if classicSieve (6400 - j) then
      classicCharge (6400 - j) (classicTable j) else classicTable j

def classicUnit (w : ℕ) : ℚ := (w : ℚ) / classicScale

theorem classicUnit_mono : Monotone classicUnit := by
  intro a b h
  unfold classicUnit
  gcongr

theorem classicSieve_prime {p : ℕ} (pp : p.Prime) (hp : 5 ≤ p) : classicSieve p = true := by
  rw [classicSieve, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
  apply pp.coprime_factorial_of_lt
  split_ifs <;> omega

theorem classicCharge_bound {p : ℕ} (hp : 5 ≤ p) (hmax : p ≤ 6400) (w : ℕ) :
    classicLoss p + classicFactor p * classicUnit w ≤ classicUnit (classicCharge p w) := by
  have hq : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq : 0 < (p : ℚ) - 1 := by linarith
  have hs : (0 : ℚ) < classicScale := by norm_num [classicScale]
  have hd : 0 < 16 * ((p-1) * (p-1)) := by
    have : 0 < p - 1 := by omega
    positivity
  have hb : (16 * ((p - 1) * (p - 1)) + 20 * (3 * p - 1)) * w + 25 * classicScale <
      16 * ((p - 1) * (p - 1)) * classicCharge p w :=
    Nat.lt_mul_div_succ _ hd
  have hc : ((16 : ℚ) * ((p - (1 : ℚ)) * (p - (1 : ℚ))) + 20 * (3 * (p : ℚ) - 1)) *
      w + 25 * classicScale < 16 * ((p - (1 : ℚ)) * (p - (1 : ℚ))) * classicCharge p w := by
    have hc' := (Nat.cast_lt (α := ℚ)).mpr hb
    push_cast [Nat.cast_sub (show 1 ≤ p from by omega),
      Nat.cast_sub (show 1 ≤ 3 * p from by omega)] at hc'
    exact hc'
  unfold classicLoss classicFactor classicUnit
  rw [show classicDelta p = 1 / 5 by simp [classicDelta, hmax]]
  field_simp
  linarith

theorem classicCharge_ge {p : ℕ} (hp : 5 ≤ p) (hmax : p ≤ 6400) (w : ℕ) :
    classicUnit w ≤ classicUnit (classicCharge p w) := by
  apply le_trans _ (classicCharge_bound hp hmax w)
  have hq : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have hh : 0 ≤ 3 * (p : ℚ) - 1 := by linarith
  have hw : 0 ≤ classicUnit w := by unfold classicUnit; positivity
  unfold classicLoss classicFactor
  rw [show classicDelta p = 1 / 5 by simp [classicDelta, hmax], add_mul, one_mul]
  have hd : (0 : ℚ) ≤ 1 - 1/5 := by norm_num
  exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))

theorem classicTable_bound (j : ℕ) (hj : j ≤ 6396)
    (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ 6401 - j ≤ p) :
    classicCost ps ≤ classicUnit (classicTable j) := by
  induction j generalizing ps with
  | zero =>
    apply le_trans (classicTailBound ps hs hp 0 (fun q hq =>
      by rw [Nat.add_zero]; exact Nat.monotone_primeCounting' (a := 6401) (b := q) (hp q hq).2))
    norm_num [classicPotential, classicUnit, classicTable, classicScale]
  | succ j ih =>
    let n := 6400 - j
    have hn : 5 ≤ n := by unfold n; omega
    have hn' : n ≤ 6400 := Nat.sub_le _ _
    have hj' : j ≤ 6396 := by omega
    have hsame : classicUnit (classicTable j) ≤ classicUnit (classicTable (j+1)) := by
      rw [classicTable]
      split
      · exact classicCharge_ge hn hn' _
      · exact le_rfl
    by_cases hnext : ∀ p ∈ ps, Nat.Prime p ∧ 6401 - j ≤ p
    · exact le_trans (ih hj' ps hs hnext) hsame
    cases ps with
    | nil => exact False.elim (hnext (by simp))
    | cons p ps =>
      obtain ⟨hps, hs'⟩ := List.pairwise_cons.mp hs
      obtain ⟨pp, hlo⟩ := hp p (by simp)
      have hrest : ∀ q ∈ ps, Nat.Prime q ∧ 6401 - j ≤ q := by
        intro q hq
        exact ⟨(hp q (List.mem_cons_of_mem _ hq)).1, by have := hps q hq; omega⟩
      have he : p = 6400 - j := by
        by_contra hne
        apply hnext
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨pp, by omega⟩
        exact hrest q hq
      subst p
      simp only [classicTable, classicSieve_prime pp hn, ↓reduceIte, classicCost]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left
        (ih hj' ps hs' hrest) (classicFactor_nonneg hn)) _).trans (classicCharge_bound hn hn' _)

theorem classicTable_end : classicTable 6396 = 976318851081 := by decide +kernel

theorem classicTable_middle : classicTable 5888 = 2018653656 := by decide +kernel

theorem classicCost_lt_one (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ 5 ≤ p) : classicCost ps < 1 := by
  apply lt_of_le_of_lt (classicTable_bound 6396 (by decide) ps hs hp)
  rw [classicTable_end]
  norm_num [classicUnit, classicScale]

theorem classicCost_after_prefix (ps : List ℕ) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ 513 ≤ p) : classicCost ps ≤ 2018653656 / 1000000000000 := by
  apply le_trans (classicTable_bound 5888 (by decide) ps hs hp)
  rw [classicTable_middle]
  norm_num [classicUnit, classicScale]

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.classicUnit_mono
#print axioms OddCoveringSystemsDistortion.classicSieve_prime
#print axioms OddCoveringSystemsDistortion.classicCharge_bound
#print axioms OddCoveringSystemsDistortion.classicCharge_ge
#print axioms OddCoveringSystemsDistortion.classicTable_bound
#print axioms OddCoveringSystemsDistortion.classicTable_end
#print axioms OddCoveringSystemsDistortion.classicTable_middle
#print axioms OddCoveringSystemsDistortion.classicCost_lt_one
#print axioms OddCoveringSystemsDistortion.classicCost_after_prefix
