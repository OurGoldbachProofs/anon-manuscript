module

public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmParity
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmResidues
public import IdealWaringMahlerThreeHalvesAndAbcSystems.IwmGrid

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Iwm

theorem zero_run {x : ℝ} (h : ZNumber x) (n l : ℕ)
    (hz : ∀ i < l, bit ⌊x⌋₊ (n+i) = 0) :
    frac 3 2 x (n+l) = frac 3 2 x n * (3/2:ℝ)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he := fractional_trajectory h (n+l)
    rw [hz l (by omega),Nat.cast_zero,ih (fun i hi => hz i (by omega))] at he
    rw [← Nat.add_assoc,pow_succ]
    linarith

theorem frac_pos {x : ℝ} (h : ZNumber x) (n : ℕ) : 0 < frac 3 2 x n := by
  have hw : Window 3 2 x (1/(↑(2:ℕ):ℝ)) := by simpa [ZNumber] using h
  exact lt_of_le_of_ne (Int.fract_nonneg _)
    (Ne.symm (no_integral_visit (by decide) (by decide) (by decide) hw))

theorem run_cost {x : ℝ} (h : ZNumber x) (n l : ℕ)
    (hz : ∀ i < l, bit ⌊x⌋₊ (n+i) = 0) :
    Real.log (frac 3 2 x n) + l * Real.log (3/2) < 0 := by
  have hl := Real.log_neg (frac_pos h (n+l)) ((h.2 _).trans (by norm_num))
  rw [zero_run h n l hz, Real.log_mul (frac_pos h n).ne' (by positivity), Real.log_pow] at hl
  exact hl

theorem jump_increases {m : ℕ} (hm : 0 < m) : m < jump m := by unfold jump; omega

theorem no_periodic_bits {m : ℕ} (hm : 0 < m) (n t : ℕ) (ht : 0 < t)
    (h : ∀ i, bit m (n+i) = bit m (n+t+i)) : False := by
  have he : path m n = path m (n+t) := by
    apply parity_injective
    funext i
    simpa only [bit,path_add] using h i
  have hp (i : ℕ) : 0 < path m i := by
    induction i with
    | zero => exact hm
    | succ i ih => exact ih.trans (jump_increases ih)
  have hs : StrictMono (path m) := strictMono_nat_of_lt_succ (fun i => jump_increases (hp i))
  exact (hs (show n < n+t by omega)).ne he

end Iwm
