import CernySynchronizingAndSpectralDescentSystems.CsaAscent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- Index by the number of points in a cell. The mass of the whole set is one.
def hinge (x : K) (r : ℕ) := max 0 (1 - r*x)

theorem support_line (j r : ℕ) (x : K)
    (hlo : 1 ≤ ((j : K)+1)*x) (hhi : j*x ≤ 1) :
    ((j : K)+1-r)*(1-j*x) ≤ hinge x r := by
  by_cases h : r ≤ j
  · apply le_trans _ (le_max_right _ _)
    have hr : (r : K) ≤ j := Nat.cast_le.mpr h
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hlo)]
  · have hr : (j : K)+1 ≤ r := by exact_mod_cast Nat.lt_of_not_ge h
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
      (sub_nonneg.mpr hhi)) (le_max_left _ _)

theorem kernel_dual {I : Type} [Fintype I] (j : ℕ) (x α : K)
    (hlo : 1 ≤ ((j : K)+1)*x) (hhi : j*x ≤ 1)
    (r : I → ℕ) (v : I → K) (hv : ∀ i, 0 ≤ v i)
    (ha : ∑ i, v i = α) (hm : ∑ i, v i * r i = 1) :
    ((j+1 : K)*α-1)*(1-j*x) ≤ ∑ i, v i * hinge x (r i) := by
  calc
    _ = ∑ i, v i * (((j : K)+1-r i)*(1-j*x)) := by
      simp only [← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, ha, hm]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (support_line j (r i) x hlo hhi) (hv i)

theorem kernel_attains (j : ℕ) (x α : K)
    (hlo : 1 ≤ ((j : K)+1)*x) (hhi : j*x ≤ 1)
    (ha : 1 ≤ ((j : K)+1)*α) (hb : (j : K)*α ≤ 1) :
    ∃ v : Bool → K, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = α ∧
      ∑ i, v i * ((if i then j else j+1 : ℕ) : K) = 1 ∧
      ∑ i, v i * hinge x (if i then j else j+1) = ((j+1 : K)*α-1)*(1-j*x) := by
  refine ⟨fun i => if i then (j+1 : K)*α-1 else 1-j*α, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact sub_nonneg.mpr hb
    · exact sub_nonneg.mpr ha
  · rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  · rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_one]
    ring
  · rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, hinge, Nat.cast_add, Nat.cast_one,
      max_eq_right (sub_nonneg.mpr hhi), max_eq_left (sub_nonpos.mpr hlo),mul_zero,add_zero]

theorem retained_interval (c H : K)
    (hh : 1 + 2*c ≤ 6*H) :
    1/2 - (1-c)/3 ≤ H ∧
    (1/3 - (1-c)/3)*(1/2 - (1/3+(1-c)/3)/2) = c*(1+c)/18 ∧
    c/18 ≤ c*(1+c)/18 := by
  refine ⟨by linarith only [hh], by ring, ?_⟩
  linarith only [sq_nonneg c]

theorem eighth_residual (c ρ k L B a : K) (hc : 0 ≤ c) (hu : c ≤ 21/10000)
    (hr : 0 ≤ ρ) (ha : 1/3 ≤ a) (hb : B ≤ 51/100)
    (hk : k = c^2/2) (hl : 61/1000 ≤ L)
    (loss : 4*ρ*(L-11*k)^3 ≤ 3*k*(B-a)) :
    ρ*L/3 ≤ 13/1000*c := by
  have hk' : 0 ≤ k := by rw [hk]; exact div_nonneg (sq_nonneg _) (by norm_num)
  have hk'' : 11*k ≤ L/2500 := by
    rw [hk]
    nlinarith only [mul_le_mul hu hu hc (by norm_num),hl]
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hl
  have cube : (9996/10000*L)^3 ≤ (L-11*k)^3 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hp.le) (by linarith only [hk'']) 3
  have up := mul_le_mul_of_nonneg_left cube (mul_nonneg (by norm_num : (0:K) ≤ 4) hr)
  have low := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:K) ≤ 61/1000) hl 2) (mul_nonneg hr hp.le)
  have bound := mul_le_mul_of_nonneg_left (sub_le_sub hb ha) (mul_nonneg
    (by norm_num : (0:K) ≤ 3) hk')
  rw [hk] at loss bound up
  linarith only [low,up,loss,bound,mul_le_mul_of_nonneg_left hu hc,hc]

theorem schedule_contradiction (c β cost saving : K)
    (hc : 0 ≤ c) (hs : cost ≤ 13/1000*c)
    (hβ : β ≤ 1/9 - c*(1+c)/18 - saving + cost)
    (ht : 220/1000000 ≤ saving ∨ (15/10000 ≤ c ∧ 150/1000000 ≤ saving)) :
    β < 1109/10000 := by
  rcases ht with H | ⟨H,H'⟩
  · linarith only [hc,hs,hβ,H,sq_nonneg c]
  · linarith only [hs,hβ,H,H',sq_nonneg c]

end CernySynchronizingAndSpectralDescentSystems
