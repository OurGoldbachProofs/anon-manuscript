module

public import SingmasterPascalAndErdosMoserSystems.SpmPeak

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

noncomputable def level (d i : ℕ) := heightAt d (peak d i) / (d.factorial : ℝ)

theorem dominates_strip {d : ℕ} (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) (h : x ≤ d-1) :
    ∃ j < d-1, heightAt d x ≤ heightAt d (peak d j) := by
  let j := min ⌊x⌋₊ (d-2)
  have a : (j:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast min_le_left _ _
  have b : x ≤ (j:ℝ)+1 := by
    unfold j
    rw [Nat.cast_min, Nat.cast_sub hd]
    push_cast
    rcases le_total (⌊x⌋₊ : ℝ) (d-2 : ℝ) with l|l
    · rw [min_eq_left l]
      exact (Nat.lt_floor_add_one x).le
    rw [min_eq_right l]
    linarith
  exact ⟨j, by unfold j; omega, peak_le d j (a.trans (Nat.floor_le hx)) b⟩

theorem step_escape {d i : ℕ} (hd : 2 ≤ d) (hi : i < d) :
    ∃ j < d-1, level (d+1) i < level d j := by
  have g := peak_open (d := d+1) (i := i) (by omega)
  have h : (i : ℝ)+1 ≤ d := by exact_mod_cast hi
  obtain ⟨y,a,b,c⟩ := strip_step (k := d) hd (x := peak (d+1) i)
    (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)
  obtain ⟨j,hj,hb⟩ := dominates_strip hd a b
  have w : heightAt (d+1) (peak (d+1) i) ≤ d * heightAt d (peak d j) :=
    c.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  refine ⟨j, hj, ?_⟩
  rw [level, level, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    div_lt_div_iff₀ (by positivity) (by positivity), ← mul_assoc,
    mul_lt_mul_iff_left₀ (by positivity)]
  linarith [peak_pos d j]

theorem peak_escape {k l : ℕ} (hk : 2 ≤ k) (hl : k < l) :
    ∃ i < k-1, ∀ j < l-1, level l j < level k i := by
  induction l, hl using Nat.le_induction with
  | base =>
    obtain ⟨i,h,b⟩ := Finset.exists_max_image (Finset.range (k-1)) (level k)
      ⟨0, Finset.mem_range.mpr (by omega)⟩
    refine ⟨i,Finset.mem_range.mp h,fun j hj => ?_⟩
    obtain ⟨r,a,c⟩ := step_escape (i := j) hk (by omega)
    exact c.trans_le (b r (Finset.mem_range.mpr a))
  | succ l hl ih =>
    obtain ⟨i,h,b⟩ := ih
    refine ⟨i,h,fun j hj => ?_⟩
    obtain ⟨r,a,c⟩ := step_escape (d := l) (i := j) (by omega) (by omega)
    exact c.trans (b r a)

end Spm
