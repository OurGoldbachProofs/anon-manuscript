module

public import SingmasterPascalAndErdosMoserSystems.SpmEnvelope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

noncomputable def heightAt (d : ℕ) (x : ℝ) := |(descPochhammer ℝ d).eval x|

theorem peak_exists (d i : ℕ) :
    ∃ x ∈ Set.Icc (i : ℝ) (i+1), IsMaxOn (heightAt d) (Set.Icc (i : ℝ) (i+1)) x :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith))
    (descPochhammer ℝ d).continuous.abs.continuousOn

noncomputable def peak (d i : ℕ) : ℝ := Classical.choose (peak_exists d i)

theorem peak_le (d i : ℕ) {x : ℝ} (a : (i : ℝ) ≤ x) (b : x ≤ i+1) :
    heightAt d x ≤ heightAt d (peak d i) :=
  (Classical.choose_spec (peak_exists d i)).2 (show x ∈ Set.Icc _ _ from ⟨a,b⟩)

theorem peak_pos (d i : ℕ) : 0 < heightAt d (peak d i) := by
  refine lt_of_lt_of_le ?_ (peak_le d i (x := i+1/2) (by linarith) (by linarith))
  rw [heightAt, abs_pos, descPochhammer_eval_eq_prod_range]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply sub_ne_zero.mpr
  rcases le_or_gt j i with h|h
  · linarith [show (j : ℝ) ≤ i by exact_mod_cast h]
  · linarith [show (i : ℝ)+1 ≤ j by exact_mod_cast h]

theorem peak_open {d i : ℕ} (hi : i < d-1) :
    (i : ℝ) < peak d i ∧ peak d i < i+1 := by
  have h := (Classical.choose_spec (peak_exists d i)).1
  change peak d i ∈ Set.Icc (i : ℝ) (i+1) at h
  have p := peak_pos d i
  unfold heightAt at p
  refine ⟨h.1.lt_of_ne fun e => ?_, h.2.lt_of_ne fun e => ?_⟩
  · rw [← e, descPochhammer_eval_natCast_of_lt (by omega), abs_zero] at p
    exact lt_irrefl _ p
  · rw [e, ← Nat.cast_succ, descPochhammer_eval_natCast_of_lt (by omega), abs_zero] at p
    exact lt_irrefl _ p

theorem peak_derivative {d i : ℕ} (hi : i < d-1) :
    (descPochhammer ℝ d).derivative.eval (peak d i) = 0 := by
  let f := descPochhammer ℝ d
  have a := peak_open hi
  have h : IsMaxOn (fun t => (f.eval t)^2) (Set.Icc (i : ℝ) (i+1)) (peak d i) := by
    intro y hy
    have b := peak_le d i hy.1 hy.2
    exact sq_le_sq.mpr b
  have e := (h.isLocalMax (Icc_mem_nhds a.1 a.2)).hasDerivAt_eq_zero
    ((f.hasDerivAt (peak d i)).pow 2)
  have p : f.eval (peak d i) ≠ 0 := abs_pos.mp (peak_pos d i)
  norm_num [p] at e
  exact e

end Spm
