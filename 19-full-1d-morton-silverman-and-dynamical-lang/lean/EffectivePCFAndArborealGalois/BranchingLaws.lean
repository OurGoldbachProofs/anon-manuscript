import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectivePCFAndArborealGalois.BranchingLaws

/-- Nested evaluation of the alternating factorial polynomial, starting at index j+1. -/
noncomputable def tail : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | d+1, j, x => x / ((j:ℝ)+1) * (1 - tail d (j+1) x)

noncomputable def symmetric (d : ℕ) (x : ℝ) := tail d 0 x

noncomputable def binomial (d : ℕ) (x : ℝ) := 1 - (1 - x / (d:ℝ))^d

theorem tail_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (d j : ℕ) :
    0 ≤ tail d j x ∧ tail d j x ≤ x / ((j:ℝ)+1) := by
  induction d generalizing j with
  | zero => simp only [tail]; exact ⟨le_rfl, by positivity⟩
  | succ d ih =>
    obtain ⟨hl,hu⟩ := ih (j+1)
    have he : x / (((j+1:ℕ):ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    rw [tail]
    exact ⟨mul_nonneg (by positivity) (by linarith),
      mul_le_of_le_one_right (by positivity) (by linarith)⟩

theorem series_bounds {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x / (1+x) ≤ symmetric d x ∧ symmetric d x ≤ x - x^2 / 3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  have ht := tail_bounds hx hx' k 2
  norm_num at ht
  rw [Nat.add_comm, symmetric, tail, tail]
  norm_num
  have hil : x / (1+x) ≤ x * (1-x/2) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]
  constructor
  · exact hil.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [ht.1]) hx)
  · have e : x/3 ≤ x/2 * (1 - tail k 2 x) := by
      nlinarith [ht.2]
    nlinarith [mul_le_mul_of_nonneg_left e hx]

theorem geometric_loss {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) (n : ℕ) :
    1 - (1-t)^(n+2) ≤ ((n:ℝ)+2)*t-t^2 := by
  induction n with
  | zero => norm_num; nlinarith
  | succ n ih =>
    rw [pow_succ _ (n+2), Nat.cast_succ]
    have he : (1-t)^(n+2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

theorem binomial_bounds {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x / (1+x) ≤ binomial d x ∧ binomial d x ≤ x - x^2 / (d:ℝ)^2 := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  let t := x / (d:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by unfold t; rw [div_le_iff₀ hd0]; linarith
  have he : (d:ℝ)*t = x := by unfold t; field_simp
  change x / (1+x) ≤ 1 - (1-t)^d ∧ 1 - (1-t)^d ≤ _
  constructor
  · have hb := one_add_mul_le_pow (show -2 ≤ t by linarith) d
    rw [he] at hb
    have h : (1+x)*(1-t)^d ≤ 1 := by
      apply le_trans (mul_le_mul_of_nonneg_right hb (pow_nonneg (sub_nonneg.mpr ht') d))
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hl : 1 - (1-t)^d ≤ (d:ℝ)*t-t^2 := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hd
      rw [hn, Nat.add_comm, Nat.cast_add, Nat.cast_ofNat]
      exact geometric_loss ht ht' n
    rw [he] at hl
    simpa only [t, div_pow] using hl

noncomputable def sequence (f : ℝ → ℝ) (n : ℕ) := f^[n] 1

theorem rate (f : ℝ → ℝ) (C : ℝ) (hc : 0 < C)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x/(1+x) ≤ f x ∧ f x ≤ x-x^2/C)
    (n : ℕ) : 1 / ((n:ℝ)+1) ≤ sequence f n ∧ sequence f n ≤ C / ((n:ℝ)+C) := by
  induction n with
  | zero => simp [sequence, hc.ne']
  | succ n ih =>
    let x := sequence f n
    have hl : 0 < x := lt_of_lt_of_le (by positivity) ih.1
    have hu : x ≤ 1 := ih.2.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
    obtain ⟨h1,h2⟩ := h x hl.le hu
    have hf : 0 < f x := lt_of_lt_of_le (by positivity) h1
    have hstep : sequence f (n+1) = f x := Function.iterate_succ_apply' _ _ _
    rw [hstep, Nat.cast_succ]
    constructor
    · apply le_trans _ h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e : 1 ≤ x * ((n:ℝ)+1) := (div_le_iff₀ (by positivity)).mp ih.1
      linarith
    · have he : f x * (C+x) ≤ C*x := by
        have ht := mul_le_mul_of_nonneg_right h2 (show 0 ≤ C+x by positivity)
        field_simp at ht
        nlinarith [show 0 ≤ x^3 by positivity]
      have hh : x * ((n:ℝ)+C) ≤ C := (le_div_iff₀ (by positivity)).mp ih.2
      rw [le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_right _ hl
      nlinarith [mul_le_mul_of_nonneg_left hh hf.le]

theorem symmetric_rate {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    1 / ((n:ℝ)+1) ≤ sequence (symmetric d) n ∧
    sequence (symmetric d) n ≤ 3 / ((n:ℝ)+3) :=
  rate _ _ (by norm_num) (fun _ => series_bounds hd) n

theorem binomial_rate {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    1 / ((n:ℝ)+1) ≤ sequence (binomial d) n ∧
    sequence (binomial d) n ≤ (d:ℝ)^2 / ((n:ℝ)+(d:ℝ)^2) :=
  rate _ _ (by have : 0 < d := (by omega); positivity) (fun _ => binomial_bounds hd) n

theorem binary (x : ℝ) : symmetric 2 x = x - x^2 / 2 := by
  norm_num [symmetric, tail]
  ring

/-- The conditional average after independent swaps below a known set of fixed vertices. -/
theorem conditional_mean (k : ℕ) :
    (∑ b : Fin k → Bool, ∑ i : Fin k, if b i then (0:ℕ) else 2) =
    Fintype.card (Fin k → Bool) * k := by
  rw [Finset.sum_comm]
  have he (i : Fin k) :
      (∑ b : Fin k → Bool, if b i then (0:ℕ) else 2) = Fintype.card (Fin k → Bool) := by
    let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
      ⟨fun b j => !(b j), fun b j => !(b j), by intro b; funext j; simp, by intro b; funext j; simp⟩
    let g := fun b : Fin k → Bool => if b i then (0:ℕ) else 2
    have hh : (∑ b, g (e b)) = ∑ b, g b := Equiv.sum_comp e g
    have ha : (∑ b, (g (e b) + g b)) = Fintype.card (Fin k → Bool) * 2 := by
      have hv (b : Fin k → Bool) : g (e b) + g b = 2 := by
        cases h : b i <;> simp [g,e,h]
      simp [hv]
    rw [Finset.sum_add_distrib, hh] at ha
    change (∑ b, g b) = _
    omega
  simp_rw [he]
  simp [Nat.mul_comm]

end EffectivePCFAndArborealGalois.BranchingLaws

#print axioms EffectivePCFAndArborealGalois.BranchingLaws.tail_bounds
#print axioms EffectivePCFAndArborealGalois.BranchingLaws.series_bounds
#print axioms EffectivePCFAndArborealGalois.BranchingLaws.geometric_loss
#print axioms EffectivePCFAndArborealGalois.BranchingLaws.binomial_bounds
#print axioms EffectivePCFAndArborealGalois.BranchingLaws.rate
#print axioms EffectivePCFAndArborealGalois.BranchingLaws.symmetric_rate
#print axioms EffectivePCFAndArborealGalois.BranchingLaws.binomial_rate
#print axioms EffectivePCFAndArborealGalois.BranchingLaws.binary
#print axioms EffectivePCFAndArborealGalois.BranchingLaws.conditional_mean
