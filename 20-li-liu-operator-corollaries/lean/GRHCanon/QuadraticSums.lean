module

/- The prime-power removal and finite summation arguments adapt
   GRHDeep.LogLOne and GRHDeep.LogLBlocks (Apache-2.0). -/
public import GRHDeepExt.IharaPrefix

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon
noncomputable section
open GRHPillars GRHPillars.Sharp GRHDeepExt Finset Real
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

namespace Splitting

variable {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ}

/-- Discard higher powers uniformly, also for a bounded ramp weight. -/
theorem remove_powers (hx : 1 ≤ x) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊, twist χ n * w n) -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, twist χ p * w p‖ ≤ 2 * √x * log x := by
  let f (n : ℕ) := twist χ n * w n
  have he : Nat.primesLE ⌊x⌋₊ = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primesLE,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [he,show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ from Icc_succ_left_eq_Ioc 0 _,
    ← sum_filter_add_sum_filter_not _ Nat.Prime f,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (le_trans ?_ (Chebyshev.psi_sub_theta_le hx))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  refine sum_le_sum fun n _ => ?_
  unfold f twist
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_of_le_one_right (by positivity) (hw n)).trans
    (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _))

def theta (n : ℕ) : ℂ := ∑ p ∈ Nat.primesLE n, χ p * (log p : ℂ)

/-- Keep the logarithms of the conductor and of the summation length separate. -/
theorem theta_mixed [NeZero q] (hg : PrimitiveGRH) (hχ : χ ≠ 1) (hx : 8 ≤ x) :
    ‖theta χ ⌊x⌋₊‖ ≤ (10^15 + 2) * √x * log (3 * (q:ℝ) * x) * log (3*x) := by
  have he : theta χ ⌊x⌋₊ = ∑ p ∈ Nat.primesLE ⌊x⌋₊, twist χ p := by
    refine sum_congr rfl fun p hp => ?_
    rw [twist,vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
  have hr := remove_powers χ (x := x) (by linarith) (fun _ => 1) (fun _ => norm_one.le)
  simp only [mul_one] at hr
  rw [norm_sub_rev] at hr
  rw [he]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hr (Ihara.psi_mixed hg χ hχ hx)).trans ?_)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hl : log x ≤ log (3 * (q:ℝ) * x) :=
    log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
  have hp : 0 ≤ log x := log_nonneg (by linarith)
  have ht := le_mul_of_one_le_right (hp.trans hl) (one_le_log (show 4 ≤ 3*x by linarith))
  linarith only [mul_le_mul_of_nonneg_left (hl.trans ht) (sqrt_nonneg x)]

def edge (n : ℕ) : ℂ := theta χ n * ((log n)⁻¹ : ℝ)
def step (n : ℕ) : ℂ := theta χ n * (((log n)⁻¹ - (log (↑(n+1 : ℕ)))⁻¹ : ℝ) : ℂ)

theorem abel {Y K : ℕ} (hk : Y ≤ K) :
    (∑ p ∈ Nat.primesLE K, χ p) - (∑ p ∈ Nat.primesLE Y, χ p) =
      edge χ K - edge χ Y + ∑ n ∈ Ico Y K, step χ n := by
  induction K, hk using Nat.le_induction with
  | base => simp
  | succ K hk ih =>
    rw [sum_Ico_succ_top hk]
    unfold edge step theta at *
    rw [Nat.primesLE_succ,Complex.ofReal_sub]
    split
    · rename_i hp
      have hh : K+1 ∉ Nat.primesLE K := by simp [Nat.mem_primesLE]
      have ht : (log (↑(K+1:ℕ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [sum_insert hh,sum_insert hh,add_sub_assoc,ih,add_mul,mul_assoc]
      simp only [Complex.ofReal_inv,mul_inv_cancel₀ ht]
      ring
    · rw [ih]
      ring

theorem block {Y K : ℕ} (hY : 2 ≤ Y) (hk : Y ≤ K)
    {B : ℝ} (hb : ∀ n ∈ Icc Y K, ‖theta χ n‖ ≤ B) :
    ‖(∑ p ∈ Nat.primesLE K, χ p) - (∑ p ∈ Nat.primesLE Y, χ p)‖ ≤
      2 * B / log Y := by
  have hp (n : ℕ) (hn : Y ≤ n) : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  let w (n : ℕ) : ℝ := (log n)⁻¹
  have he (n : ℕ) (hn : n ∈ Icc Y K) : ‖edge χ n‖ ≤ B * w n := by
    have hl := log_pos (hp n (mem_Icc.mp hn).1)
    have hw : 0 ≤ w n := by unfold w; positivity
    rw [edge,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (hb n hn) hw
  have ht : ‖∑ n ∈ Ico Y K, step χ n‖ ≤ B * (w Y - w K) := by
    apply (norm_sum_le _ _).trans
    rw [← neg_sub,← sum_Ico_sub w hk,← sum_neg_distrib,mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    have hn0 := zero_lt_one.trans (hp n hl)
    have hn1 : (n:ℝ) ≤ (↑(n+1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    have hw : w (n+1) ≤ w n :=
      by simpa only [w,one_div] using one_div_le_one_div_of_le (log_pos (hp n hl)) (log_le_log hn0 hn1)
    rw [step,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hw),neg_sub]
    exact mul_le_mul_of_nonneg_right (hb n (mem_Icc.mpr ⟨hl,hu.le⟩)) (sub_nonneg.mpr hw)
  rw [abel χ hk]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (he K (mem_Icc.mpr ⟨hk,le_rfl⟩))
      (he Y (mem_Icc.mpr ⟨le_rfl,hk⟩)))) ht).trans_eq ?_)
  unfold w
  ring

theorem trivial_bound (N : ℕ) : ‖∑ p ∈ Nat.primesLE N, χ p‖ ≤ N := by
  have h : Nat.primesLE N ⊆ Icc 1 N := fun p hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
  refine (norm_sum_le _ _).trans ((sum_le_sum fun (p : ℕ) _ => χ.norm_le_one p).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card h).trans (by simp)

end Splitting
open Splitting

/-- Uniform nonprincipal character estimate on primes. There is no
restriction relating the modulus to the real cutoff. -/
theorem prime_character_sum (hg : PrimitiveGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {x : ℝ} (hx : 4 ≤ x) :
    ‖∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p‖ ≤ 10^17 * √x * log (3 * (q:ℝ) * x) := by
  have hx0 : 0 < x := by linarith
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hlog : 1 ≤ log (3 * (q:ℝ) * x) :=
    one_le_log (hx.trans (le_mul_of_one_le_left hx0.le (by linarith)))
  have hs : 1 ≤ √x := one_le_sqrt.mpr (by linarith)
  have ht : √x ≤ √x * log (3 * (q:ℝ) * x) := le_mul_of_one_le_right (sqrt_nonneg x) hlog
  rcases le_total x 64 with h | h
  · refine (trivial_bound χ _).trans ((Nat.floor_le hx0.le).trans ?_)
    linarith only [h,hs,ht]
  let Y := ⌈√x⌉₊
  have hy : √x ≤ Y := Nat.le_ceil _
  have h8 : 8 ≤ √x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hY : 8 ≤ Y := by exact_mod_cast h8.trans hy
  have hy' : (Y:ℝ) < √x + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  have hk : Y ≤ ⌊x⌋₊ := Nat.le_floor (by nlinarith [sq_sqrt hx0.le])
  let B := (10^15 + 2) * √x * log (3 * (q:ℝ) * x) * log (3*x)
  have hb (n : ℕ) (hn : n ∈ Icc Y ⌊x⌋₊) : ‖theta χ n‖ ≤ B := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have hn8 : (8:ℝ) ≤ n := by exact_mod_cast hY.trans hl
    have hnx := (Nat.cast_le.mpr hu).trans (Nat.floor_le hx0.le)
    have h₁ : 0 ≤ log (3 * (q:ℝ) * n) :=
      log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    have h₂ : 0 ≤ log (3 * (n:ℝ)) := log_nonneg (by linarith)
    have hm := theta_mixed χ hg hχ hn8
    rw [Nat.floor_natCast] at hm
    refine hm.trans ?_
    unfold B
    gcongr
  have htail := block χ (by omega) hk hb
  have he : log x / 2 ≤ log Y := (log_sqrt hx0.le).symm.trans_le (log_le_log (by linarith) hy)
  have hp : 0 < log x := log_pos (by linarith)
  have hb' : 2 * B / log Y ≤ 8 * (10^15 + 2) * √x * log (3 * (q:ℝ) * x) := by
    rw [div_le_iff₀ (by linarith : 0 < log Y)]
    unfold B
    have hc := mul_le_mul_of_nonneg_left (log_three_mul_le hx)
      (show 0 ≤ (10^15 + 2) * √x * log (3 * (q:ℝ) * x) by positivity)
    have hd := mul_le_mul_of_nonneg_left he
      (show 0 ≤ (10^15 + 2) * √x * log (3 * (q:ℝ) * x) by positivity)
    linarith only [hc,hd]
  refine (norm_le_norm_sub_add _ _).trans
    ((add_le_add (htail.trans hb') (trivial_bound χ Y)).trans ?_)
  linarith only [ht,hy',hs]

end
end GRHCanon
