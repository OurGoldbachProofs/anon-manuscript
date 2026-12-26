module

public import GRHApex.UnweightedGoldbach

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open Finset GRHDeepExt
open scoped Classical

/-- Relative error of the ordinary ordered count against the Hardy–Littlewood term. -/
def pairError (m : ℕ) : ℝ :=
  |(r₂ m : ℝ) / (singularSeries m * m / Real.log m ^ 2) - 1|

namespace Full

variable {m : ℕ} {δ ε : ℝ}

theorem summand_bounds {p : ℕ} (hp : p ∈ firstPrimes m) :
    0 ≤ Real.log p ∧ Real.log p ≤ Real.log m ∧
    0 ≤ Real.log (↑(m-p : ℕ) : ℝ) ∧ Real.log (↑(m-p : ℕ) : ℝ) ≤ Real.log m := by
  obtain ⟨h1,h2⟩ := first_mem.mp hp
  have h3 := h2.pos
  have h4 : (1:ℝ) ≤ p := by exact_mod_cast h1.pos
  have h5 : (1:ℝ) ≤ ↑(m-p : ℕ) := by exact_mod_cast h3
  exact ⟨Real.log_nonneg h4,Real.log_le_log (by linarith) (by exact_mod_cast (show p ≤ m by omega)),
    Real.log_nonneg h5,Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.sub_le _ _))⟩

theorem log_upper (m : ℕ) : ψ₂ m ≤ r₂ m * Real.log m ^ 2 := by
  rw [r₂, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ha,hb,hc,hd⟩ := summand_bounds hp
  rw [sq]
  exact mul_le_mul hb hd hc (ha.trans hb)

private theorem short_end (m : ℕ) (y : ℝ) (hy : 0 < y) (f : ℕ → ℕ)
    (hpos : ∀ p ∈ firstPrimes m, 0 < f p) (hinj : Set.InjOn f (firstPrimes m)) :
    (∑ p ∈ firstPrimes m, if (f p:ℝ) ≤ y then Real.log m ^ 2 else 0) ≤
      y * Real.log m ^ 2 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans ?_ (Nat.floor_le hy.le)
  apply Nat.cast_le.mpr
  have hcard : ((firstPrimes m).filter fun p => (f p:ℝ) ≤ y).card ≤ (Icc 1 ⌊y⌋₊).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨hpos p hp,Nat.le_floor h⟩
    · exact hinj.mono (filter_subset _ _)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcard

/-- Cubing the elementary exponential bound makes the cost of both
short ends explicit, including their two logarithmic factors. -/
theorem end_cost {L : ℝ} (hd : 0 < δ) (hL : 54 / δ ^ 4 ≤ L) :
    2 * Real.exp ((1-δ)*L) * L^2 ≤ δ * Real.exp L := by
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have he : (δ*L/3)^3 ≤ Real.exp (δ*L) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ δ*L/3)
      (show δ*L/3 ≤ Real.exp (δ*L/3) by linarith only [Real.add_one_le_exp (δ*L/3)]) 3
    rw [← Real.exp_nat_mul] at h
    push_cast at h
    convert h using 2
    ring
  have ht : 2*L^2 ≤ δ * Real.exp (δ*L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hd.le)
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hL) (sq_nonneg L)]
  have hh := mul_le_mul_of_nonneg_right ht (Real.exp_pos ((1-δ)*L)).le
  rw [mul_assoc δ, ← Real.exp_add, show δ*L + (1-δ)*L = L by ring] at hh
  linarith only [hh]

theorem log_lower (hm : 1 < m) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hL : 54 / δ ^ 4 ≤ Real.log m) :
    (1-2*δ) * (r₂ m * Real.log m ^ 2) ≤ ψ₂ m + δ*m := by
  let L := Real.log (m:ℝ)
  let y := Real.exp ((1-δ)*L)
  have hy : 0 < y := Real.exp_pos _
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have h0 : 0 < L := Real.log_pos hm'
  have h1 := short_end m y hy id (fun _ hp => (first_mem.mp hp).1.pos) (Set.injOn_id _)
  have h2 := short_end m y hy (fun p => m-p) (fun _ hp => (first_mem.mp hp).2.pos) (by
    intro p hp r hr h
    have := (first_mem.mp hp).2.pos
    have := (first_mem.mp hr).2.pos
    dsimp only at h
    omega)
  have htail : 2*y*L^2 ≤ δ*m := by
    have hc := end_cost hd hL
    rw [Real.exp_log (by linarith : 0 < (m:ℝ))] at hc
    exact hc
  have hv : (1-2*δ) * L^2 ≤ L^2 := by
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have hsum : ∑ _p ∈ firstPrimes m, (1-2*δ) * L^2 ≤
      ∑ p ∈ firstPrimes m, (Real.log p * Real.log (↑(m-p : ℕ) : ℝ) +
        ((if (p:ℝ) ≤ y then L^2 else 0) +
          (if (↑(m-p : ℕ) : ℝ) ≤ y then L^2 else 0))) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨ha,_,hc,_⟩ := summand_bounds hp
    have ht := mul_nonneg ha hc
    by_cases ha' : (p:ℝ) ≤ y
    · rw [ite_eq_left ha']
      split <;> linarith only [hv,ht,sq_nonneg L]
    rw [ite_eq_right ha', zero_add]
    by_cases hb' : (↑(m-p : ℕ) : ℝ) ≤ y
    · rw [ite_eq_left hb']
      linarith only [hv,ht]
    rw [ite_eq_right hb', add_zero]
    have u := Real.log_le_log hy (le_of_not_ge ha')
    have v := Real.log_le_log hy (le_of_not_ge hb')
    unfold y at u v
    rw [Real.log_exp] at u v
    have hz : 0 ≤ (1-δ)*L := mul_nonneg (by linarith) h0.le
    linarith only [mul_le_mul u v hz ha, sq_nonneg (δ*L)]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at hsum
  change (1-2*δ) * (↑(firstPrimes m).card * L^2) ≤
    (∑ p ∈ firstPrimes m, Real.log p * Real.log (↑(m-p : ℕ) : ℝ)) + δ*m
  simp only [id_eq] at h1
  unfold L at *
  linarith only [hsum,h1,h2,htail]

end Full

/-- The explicit cutoff used to convert log weights to ordinary counts. -/
def logCutoff (ε : ℝ) : ℝ := 54 / (min (ε/8) (1/8))^4

theorem remove_logs {m : ℕ} {ε : ℝ} (he : Even m) (hm : 1 < m) (hε : 0 < ε)
    (hx : logCutoff ε ≤ Real.log m)
    (h : |ψ₂ m - singularSeries m * m| ≤ ε/8 * m) :
    pairError m ≤ ε := by
  let δ := min (ε/8) (1/8)
  let M := singularSeries m * m
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hu : δ ≤ 1/8 := min_le_right _ _
  have hv : δ ≤ ε/8 := min_le_left _ _
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hL := Real.log_pos hm'
  have hs : (m:ℝ) ≤ M := le_mul_of_one_le_left (by positivity) (singular_lower (by omega) he)
  have hp : 0 < M := by linarith
  have hl := Full.log_lower hm hd hu hx
  have hb := Full.log_upper m
  have h' : |ψ₂ m - M| ≤ ε/8 * M :=
    h.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hk : 1 + ε/8 + δ ≤ (1-2*δ)*(1+ε) := by
    linarith only [hv,mul_le_mul_of_nonneg_right hu hε.le,hε]
  have htop : (r₂ m:ℝ) * Real.log m ^ 2 ≤ (1+ε)*M := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-2*δ by linarith)
    linarith only [hl,(abs_le.mp h').2,mul_le_mul_of_nonneg_left hs hd.le,
      mul_le_mul_of_nonneg_right hk hp.le]
  change |(r₂ m:ℝ) / (M / Real.log m ^ 2) - 1| ≤ ε
  rw [div_div_eq_mul_div, abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [hb,htop,(abs_le.mp h').1,hε,
    mul_pos hε hp]

end
end GRHApex
