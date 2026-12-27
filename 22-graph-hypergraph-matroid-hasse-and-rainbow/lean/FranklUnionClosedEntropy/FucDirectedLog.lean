/-
Adapted from Jing Qian's single-stage posterior resampling proof.
Copyright (c) 2026 Jing Qian. Released under the MIT license in LICENSE.
See the accompanying report for changes to the parameters and certificates.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace FranklUnionClosedEntropy

def UNIT : ℕ := 1000000000

noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]
lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  simp [binEnt, add_comm]

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

lemma binEnt_eq {x : ℝ} : binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  simp only [binEnt, Real.negMulLog]; ring

def reducedLogLo (a b : ℕ) : ℕ :=
  let u := a - b
  let v := a + b
  let p1 := UNIT * u / v
  let p3 := p1 * u * u / (v * v)
  let p5 := p3 * u * u / (v * v)
  let p7 := p5 * u * u / (v * v)
  let p9 := p7 * u * u / (v * v)
  let p11 := p9 * u * u / (v * v)
  2 * (p1 / 1) + 2 * (p3 / 3) + 2 * (p5 / 5) + 2 * (p7 / 7) + 2 * (p9 / 9) + 2 * (p11 / 11)

def LOG2_LO : ℕ := 693147072
def LOG2_HI : ℕ := 693147183

lemma LOG2_LO_eq : LOG2_LO = reducedLogLo 2 1 := by decide

def logTab (i : ℕ) : ℕ :=
  match i / 8, i % 8 with
  |  0, 0 => 0          |  0, 1 => 7782138    |  0, 2 => 15504184   |  0, 3 => 23167058
  |  0, 4 => 30771656   |  0, 5 => 38318862   |  0, 6 => 45809534   |  0, 7 => 53244512
  |  1, 0 => 60624620   |  1, 1 => 67950660   |  1, 2 => 75223418   |  1, 3 => 82443664
  |  1, 4 => 89612154   |  1, 5 => 96729622   |  1, 6 => 103796788  |  1, 7 => 110814362
  |  2, 0 => 117783032  |  2, 1 => 124703476  |  2, 2 => 131576352  |  2, 3 => 138402320
  |  2, 4 => 145182006  |  2, 5 => 151916038  |  2, 6 => 158605024  |  2, 7 => 165249568
  |  3, 0 => 171850252  |  3, 1 => 178407654  |  3, 2 => 184922336  |  3, 3 => 191394848
  |  3, 4 => 197825740  |  3, 5 => 204215536  |  3, 6 => 210564762  |  3, 7 => 216873934
  |  4, 0 => 223143548  |  4, 1 => 229374098  |  4, 2 => 235566068  |  4, 3 => 241719932
  |  4, 4 => 247836158  |  4, 5 => 253915204  |  4, 6 => 259957520  |  4, 7 => 265963542
  |  5, 0 => 271933712  |  5, 1 => 277868448  |  5, 2 => 283768168  |  5, 3 => 289633288
  |  5, 4 => 295464208  |  5, 5 => 301261326  |  5, 6 => 307025028  |  5, 7 => 312755702
  |  6, 0 => 318453724  |  6, 1 => 324119462  |  6, 2 => 329753282  |  6, 3 => 335355534
  |  6, 4 => 340926582  |  6, 5 => 346466762  |  6, 6 => 351976418  |  6, 7 => 357455882
  |  7, 0 => 362905488  |  7, 1 => 368325554  |  7, 2 => 373716404  |  7, 3 => 379078346
  |  7, 4 => 384411694  |  7, 5 => 389716746  |  7, 6 => 394993802  |  7, 7 => 400243156
  |  8, 0 => 405465102  |  8, 1 => 410659920  |  8, 2 => 415827890  |  8, 3 => 420969288
  |  8, 4 => 426084390  |  8, 5 => 431173458  |  8, 6 => 436236760  |  8, 7 => 441274554
  |  9, 0 => 446287096  |  9, 1 => 451274636  |  9, 2 => 456237428  |  9, 3 => 461175706
  |  9, 4 => 466089722  |  9, 5 => 470979710  |  9, 6 => 475845898  |  9, 7 => 480688520
  | 10, 0 => 485507810  | 10, 1 => 490303982  | 10, 2 => 495077260  | 10, 3 => 499827864
  | 10, 4 => 504556004  | 10, 5 => 509261892  | 10, 6 => 513945742  | 10, 7 => 518607754
  | 11, 0 => 523248134  | 11, 1 => 527867080  | 11, 2 => 532464788  | 11, 3 => 537041454
  | 11, 4 => 541597274  | 11, 5 => 546132424  | 11, 6 => 550647106  | 11, 7 => 555141494
  | 12, 0 => 559615774  | 12, 1 => 564070124  | 12, 2 => 568504722  | 12, 3 => 572919740
  | 12, 4 => 577315346  | 12, 5 => 581691722  | 12, 6 => 586049026  | 12, 7 => 590387424
  | 13, 0 => 594707086  | 13, 1 => 599008166  | 13, 2 => 603290826  | 13, 3 => 607555224
  | 13, 4 => 611801512  | 13, 5 => 616029844  | 13, 6 => 620240378  | 13, 7 => 624433256
  | 14, 0 => 628608622  | 14, 1 => 632766626  | 14, 2 => 636907418  | 14, 3 => 641031132
  | 14, 4 => 645137910  | 14, 5 => 649227892  | 14, 6 => 653301214  | 14, 7 => 657358010
  | 15, 0 => 661398416  | 15, 1 => 665422562  | 15, 2 => 669430576  | 15, 3 => 673422594
  | 15, 4 => 677398738  | 15, 5 => 681359130  | 15, 6 => 685303902  | 15, 7 => 689233178
  | 16, 0 => 693147072
  | _, _ => 0

def checkTabTree : ℕ → ℕ → Bool
  | 0, i => i ≥ 129 || (logTab i ≤ reducedLogLo (128 + i) 128)
  | d + 1, lo => checkTabTree d lo && checkTabTree d (lo + 2 ^ d)

lemma checkTabTree_8 : checkTabTree 8 0 = true := by decide

lemma checkTabTree_spec : ∀ d lo i, lo ≤ i → i < lo + 2 ^ d → i < 129 →
    checkTabTree d lo = true → logTab i ≤ reducedLogLo (128 + i) 128
  | 0, lo, i, hlo, hhi, h129, h => by
      have hi : i = lo := by omega
      subst hi
      simp only [checkTabTree, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hge | hle
      · omega
      · exact hle
  | d + 1, lo, i, hlo, hhi, h129, h => by
      simp only [checkTabTree, Bool.and_eq_true] at h
      by_cases hmid : i < lo + 2 ^ d
      · exact checkTabTree_spec d lo i hlo hmid h129 h.1
      · have hhi' : i < (lo + 2 ^ d) + 2 ^ d := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        exact checkTabTree_spec d (lo + 2 ^ d) i (by omega) hhi' h129 h.2

lemma log_tab_le_reducedLogLo {i : ℕ} (hi : i < 129) :
    logTab i ≤ reducedLogLo (128 + i) 128 :=
  checkTabTree_spec 8 0 i (Nat.zero_le _) (by omega) hi checkTabTree_8

def quicklogLo (a b : ℕ) : ℤ :=
  let k0 : ℤ := (Nat.log2 a : ℤ) - (Nat.log2 b : ℤ)
  let a1 : ℕ := if k0 < 0 then a * 2 ^ k0.natAbs else a
  let b1 : ℕ := if k0 < 0 then b else b * 2 ^ k0.natAbs
  let a2 : ℕ := if a1 < b1 then 2 * a1 else a1
  let k : ℤ := if a1 < b1 then k0 - 1 else k0
  let j : ℕ := (a2 * 128) / b1
  let v : ℕ := j * b1
  let t : ℕ := ((a2 * 128 - v) * UNIT) / v
  let t2 : ℕ := (t * t + 2 * UNIT - 1) / (2 * UNIT)
  let kterm : ℤ := if 0 ≤ k then k * (LOG2_LO : ℤ) else k * (LOG2_HI : ℤ)
  (logTab (j - 128) : ℤ) + kterm + (t : ℤ) - (t2 : ℤ)

lemma log_one_add_ge_sub_sq {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)
      simpa using hadd.log h1.ne'
    have hd2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - x) x := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x ^ 1 / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hsub := (hasDerivAt_id' x).fun_sub hsq
      have hval : (1 : ℝ) - 2 * x ^ 1 / 2 = 1 - x := by ring
      rwa [hval] at hsub
    have hdiff := hd1.fun_sub hd2
    have hval : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by field_simp [h1.ne']; ring
    rwa [hval] at hdiff
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      positivity
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, add_zero, Real.log_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  linarith

lemma hasDerivAt_poly6 (u : ℝ) :
    HasDerivAt
      (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11))
      (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10)) u := by
  have h1 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id' u
  have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (3 * u ^ 2 / 3) u := (hasDerivAt_pow 3 u).div_const 3
  have h5 : HasDerivAt (fun u : ℝ => u ^ 5 / 5) (5 * u ^ 4 / 5) u := (hasDerivAt_pow 5 u).div_const 5
  have h7 : HasDerivAt (fun u : ℝ => u ^ 7 / 7) (7 * u ^ 6 / 7) u := (hasDerivAt_pow 7 u).div_const 7
  have h9 : HasDerivAt (fun u : ℝ => u ^ 9 / 9) (9 * u ^ 8 / 9) u := (hasDerivAt_pow 9 u).div_const 9
  have h11 : HasDerivAt (fun u : ℝ => u ^ 11 / 11) (11 * u ^ 10 / 11) u := (hasDerivAt_pow 11 u).div_const 11
  have hsum := (((((h1.fun_add h3).fun_add h5).fun_add h7).fun_add h9).fun_add h11).const_mul 2
  have hval :
      2 * (1 + 3 * u ^ 2 / 3 + 5 * u ^ 4 / 5 + 7 * u ^ 6 / 7 + 9 * u ^ 8 / 9 + 11 * u ^ 10 / 11) =
      2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) := by ring
  rwa [hval] at hsum

lemma hasDerivAt_log_ratio {u : ℝ} (hp1 : 0 < 1 + u) (hm1 : 0 < 1 - u) :
    HasDerivAt (fun u : ℝ => Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - u ^ 2)) u := by
  have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + u)) u := by
    have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    simpa using hadd.log hp1.ne'
  have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - u)) u := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    simpa using hsub.log hm1.ne'
  have hdiff := hd1.fun_sub hd2
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hval : 1 / (1 + u) - -1 / (1 - u) = 2 / (1 - u ^ 2) := by
    field_simp [hp1.ne', hm1.ne', hsq]; ring
  rwa [hval] at hdiff

lemma log_div_ge_series6 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11)
      ≤ Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun u =>
    (Real.log (1 + u) - Real.log (1 - u)) -
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11)
  have hg_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (2 * u ^ 12 / (1 - u ^ 2)) u := by
    intro u hu
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hm1 : 0 < 1 - u := by linarith [hu.2]
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hdiff := (hasDerivAt_log_ratio hp1 hm1).fun_sub (hasDerivAt_poly6 u)
    have hval : 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) =
        2 * u ^ 12 / (1 - u ^ 2) := by field_simp [hsq]; ring
    rwa [hval] at hdiff
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
      rw [(hg_deriv u hu').deriv]
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
      positivity
  have h0 : g 0 ≤ g x := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  have hdiv : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  have hg0 : g 0 = 0 := by dsimp only [g]; norm_num
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

lemma log_div_le_series6_rem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11) +
        (9 / 4) * x ^ 13 / 13 := by
  let h : ℝ → ℝ := fun u =>
    (2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11) +
      (9 / 4) * u ^ 13 / 13) - (Real.log (1 + u) - Real.log (1 - u))
  have hh_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt h (u ^ 12 * (9 / 4 - 2 / (1 - u ^ 2))) u := by
    intro u hu
    have hp1 : 0 < 1 + u := by linarith [hu.1]
    have hm1 : 0 < 1 - u := by linarith [hu.2]
    have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hd4 : HasDerivAt (fun u : ℝ => (9 / 4 : ℝ) * u ^ 13 / 13) ((9 / 4) * u ^ 12) u := by
      have hr := ((hasDerivAt_pow 13 u).const_mul (9 / 4 : ℝ)).div_const 13
      have hval : (9 / 4 : ℝ) * ((13 : ℕ) * u ^ (13 - 1)) / 13 = (9 / 4) * u ^ 12 := by
        norm_num; ring
      rwa [hval] at hr
    have hdiff := ((hasDerivAt_poly6 u).fun_add hd4).fun_sub (hasDerivAt_log_ratio hp1 hm1)
    have hval : 2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) + 9 / 4 * u ^ 12 -
        2 / (1 - u ^ 2) = u ^ 12 * (9 / 4 - 2 / (1 - u ^ 2)) := by
      field_simp [hsq]; ring
    rwa [hval] at hdiff
  have hmono : MonotoneOn h (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact fun u hu => (hh_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (1 / 3) := interior_subset hu
      rw [(hh_deriv u hu').deriv]
      have hden : 8 / 9 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
      have hden_pos : 0 < 1 - u ^ 2 := by linarith
      have hle : 2 / (1 - u ^ 2) ≤ 9 / 4 := by
        rw [div_le_iff₀ hden_pos]; linarith
      exact mul_nonneg (by positivity) (by linarith)
  have h0 : h 0 ≤ h x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hdiv : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  have hh0 : h 0 = 0 := by dsimp only [h]; norm_num
  rw [hh0] at h0
  dsimp only [h] at h0
  linarith

lemma log_two_le_LOG2_HI : Real.log 2 ≤ (LOG2_HI : ℝ) / (UNIT : ℝ) := by
  have h1 := log_div_le_series6_rem (x := (1 : ℝ) / 3) (by norm_num) le_rfl
  have h2 : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [h2] at h1
  refine h1.trans ?_
  norm_num [LOG2_HI, UNIT]

lemma nat_div_le_real_div (m n : ℕ) : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos (α := ℝ).mpr hn)]
    exact_mod_cast Nat.div_mul_le_self m n

lemma reducedLogLo_le_log {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (reducedLogLo a b : ℝ) / (UNIT : ℝ) ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  let u : ℕ := a - b
  let v : ℕ := a + b
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  let x : ℝ := (u : ℝ) / (v : ℝ)
  have hu_cast : (u : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hv_cast : (v : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one hv_pos, hu_cast, hv_cast]
    linarith [Nat.cast_pos (α := ℝ).mpr hb]
  have hab_eq : (a : ℝ) / (b : ℝ) = (1 + x) / (1 - x) := by
    have hbR : (b : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hb).ne'
    simp only [x, hu_cast, hv_cast]
    field_simp [hbR, hv_pos.ne']; ring
  let p1 := UNIT * u / v
  let p3 := p1 * u * u / (v * v)
  let p5 := p3 * u * u / (v * v)
  let p7 := p5 * u * u / (v * v)
  let p9 := p7 * u * u / (v * v)
  let p11 := p9 * u * u / (v * v)
  have hp1 : (p1 : ℝ) ≤ (UNIT : ℝ) * x := by
    simpa [p1, x, mul_div_assoc] using nat_div_le_real_div (UNIT * u) v
  have hstep : ∀ (p : ℕ) (r : ℝ), (p : ℝ) ≤ r →
      ((p * u * u / (v * v) : ℕ) : ℝ) ≤ r * x ^ 2 := by
    intro p r hpr
    have h1 := nat_div_le_real_div (p * u * u) (v * v)
    push_cast at h1
    have hx2 : (u : ℝ) * (u : ℝ) / ((v : ℝ) * (v : ℝ)) = x ^ 2 := by
      simp [x]; ring
    calc ((p * u * u / (v * v) : ℕ) : ℝ)
        ≤ (p : ℝ) * (u : ℝ) * (u : ℝ) / ((v : ℝ) * (v : ℝ)) := h1
      _ = (p : ℝ) * x ^ 2 := by rw [← hx2]; ring
      _ ≤ r * x ^ 2 := mul_le_mul_of_nonneg_right hpr (sq_nonneg x)
  have hp3 : (p3 : ℝ) ≤ (UNIT : ℝ) * x ^ 3 :=
    (hstep p1 ((UNIT : ℝ) * x) hp1).trans_eq (by ring)
  have hp5 : (p5 : ℝ) ≤ (UNIT : ℝ) * x ^ 5 :=
    (hstep p3 ((UNIT : ℝ) * x ^ 3) hp3).trans_eq (by ring)
  have hp7 : (p7 : ℝ) ≤ (UNIT : ℝ) * x ^ 7 :=
    (hstep p5 ((UNIT : ℝ) * x ^ 5) hp5).trans_eq (by ring)
  have hp9 : (p9 : ℝ) ≤ (UNIT : ℝ) * x ^ 9 :=
    (hstep p7 ((UNIT : ℝ) * x ^ 7) hp7).trans_eq (by ring)
  have hp11 : (p11 : ℝ) ≤ (UNIT : ℝ) * x ^ 11 :=
    (hstep p9 ((UNIT : ℝ) * x ^ 9) hp9).trans_eq (by ring)
  have hterm : ∀ (p k : ℕ) (r : ℝ), 0 < k → (p : ℝ) ≤ r →
      ((2 * (p / k) : ℕ) : ℝ) ≤ 2 * (r / (k : ℝ)) := by
    intro p k r hk hpr
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos (α := ℝ).mpr hk
    have h1 := nat_div_le_real_div p k
    push_cast
    have : (p : ℝ) / (k : ℝ) ≤ r / (k : ℝ) := div_le_div_of_nonneg_right hpr hkR.le
    linarith
  have hU_pos : (0 : ℝ) < (UNIT : ℝ) := by norm_num [UNIT]
  have hsum : (reducedLogLo a b : ℝ) ≤
      (UNIT : ℝ) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11)) := by
    have t1 := hterm p1 1 ((UNIT : ℝ) * x) (by norm_num) hp1
    have t3 := hterm p3 3 ((UNIT : ℝ) * x ^ 3) (by norm_num) hp3
    have t5 := hterm p5 5 ((UNIT : ℝ) * x ^ 5) (by norm_num) hp5
    have t7 := hterm p7 7 ((UNIT : ℝ) * x ^ 7) (by norm_num) hp7
    have t9 := hterm p9 9 ((UNIT : ℝ) * x ^ 9) (by norm_num) hp9
    have t11 := hterm p11 11 ((UNIT : ℝ) * x ^ 11) (by norm_num) hp11
    change (((2 * (p1 / 1) + 2 * (p3 / 3) + 2 * (p5 / 5) + 2 * (p7 / 7) +
      2 * (p9 / 9) + 2 * (p11 / 11) : ℕ) : ℝ)) ≤ _
    push_cast at t1 t3 t5 t7 t9 t11 ⊢
    linarith
  rw [hab_eq, div_le_iff₀ hU_pos]
  calc (reducedLogLo a b : ℝ)
      ≤ (UNIT : ℝ) * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11)) := hsum
    _ ≤ (UNIT : ℝ) * Real.log ((1 + x) / (1 - x)) :=
        mul_le_mul_of_nonneg_left (log_div_ge_series6 hx0 hx1) hU_pos.le
    _ = Real.log ((1 + x) / (1 - x)) * (UNIT : ℝ) := mul_comm _ _

lemma LOG2_LO_le_log_two : (LOG2_LO : ℝ) / (UNIT : ℝ) ≤ Real.log 2 := by
  rw [LOG2_LO_eq]
  simpa using reducedLogLo_le_log (a := 2) (b := 1) (by norm_num) (by norm_num)

end FranklUnionClosedEntropy
