module

public import SingmasterPascalAndErdosMoserSystems.SpmPeak

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Spm

theorem height_reflect (d : ℕ) (x : ℝ) : heightAt d (d-1-x) = heightAt d x := by
  unfold heightAt
  rw [descPochhammer_eval_eq_ascPochhammer, show (d:ℝ)-1-x-d+1 = -x by ring,
    ascPochhammer_eval_neg_eq_descPochhammer, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]

theorem peak_reflect_le {d i j : ℕ} (e : i+j+2=d) :
    heightAt d (peak d i) ≤ heightAt d (peak d j) := by
  obtain ⟨a,b⟩ := peak_open (d := d) (i := i) (by omega)
  have h : (i:ℝ)+j+2=d := by exact_mod_cast e
  rw [← height_reflect d (peak d i)]
  exact peak_le d j (by linarith) (by linarith)

theorem shift_height {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x)
    (hx' : 2*x < d) (hp : 0 < heightAt d x) : heightAt d x < heightAt d (x-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have e : heightAt (n+1) x = x * heightAt n (x-1) := by
    rw [heightAt, descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      abs_mul, abs_of_nonneg hx.le, heightAt]
  rw [e] at hp ⊢
  push_cast at hx'
  have q : 0 < heightAt n (x-1) := pos_of_mul_pos_right hp hx.le
  conv_rhs => unfold heightAt
  rw [descPochhammer_succ_eval, abs_mul,
    abs_of_neg (show x-1-n < 0 by linarith), mul_comm _ (-(x-1-n : ℝ))]
  apply mul_lt_mul_of_pos_right _ q
  linarith

theorem peak_decrease {d i j : ℕ} (hij : i < j) (hb : 2*j+2 ≤ d) :
    heightAt d (peak d j) < heightAt d (peak d i) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have g := peak_open (d := d) (i := i+1) (by omega)
    push_cast at g
    have hc : 2*((i:ℝ)+1)+2 ≤ d := by exact_mod_cast hb
    apply (shift_height (d := d) (x := peak d (i+1)) (by omega)
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith) (peak_pos _ _)).trans_le
    exact peak_le _ _ (by linarith) (by linarith)
  | succ j hj ih =>
    have g := peak_open (d := d) (i := j+1) (by omega)
    push_cast at g
    have hc : 2*((j:ℝ)+1)+2 ≤ d := by exact_mod_cast hb
    apply lt_trans _ (ih (by omega))
    apply (shift_height (d := d) (x := peak d (j+1)) (by omega)
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith) (peak_pos _ _)).trans_le
    exact peak_le _ _ (by linarith) (by linarith)

end Spm
