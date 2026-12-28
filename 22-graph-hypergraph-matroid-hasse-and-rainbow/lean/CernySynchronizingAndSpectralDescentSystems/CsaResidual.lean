import CernySynchronizingAndSpectralDescentSystems.CsaSmall
import CernySynchronizingAndSpectralDescentSystems.CsaChains

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem small_initial_residue (P : Small K) :
    3*P.E*P.L^2 ≤ 251/1000*P.c^2 := by
  rcases P.alt with h|⟨ha,_⟩
  · have he := P.cost
    rw [h,zero_mul,zero_div] at he
    linarith only [sq_nonneg P.c,mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg P.L)]
  have hl := small_first P
  have hk := small_rate P
  have hb : 99974/100000*P.L ≤ max 0 (P.L-3*P.k) :=
    (show 99974/100000*P.L ≤ P.L-3*P.k by linarith only [hl,hk.2]).trans (le_max_right _ _)
  have hp : 0 ≤ P.L := by linarith only [hl]
  have hx := pow_le_pow_left₀ (by linarith only [hp] : 0 ≤ 99974/100000*P.L) hb 3
  have ht := P.loss 0
  rw [P.init,Nat.cast_zero,zero_add] at ht
  have hm := mul_le_mul_of_nonneg_left hx P.r0
  have hr := mul_le_mul_of_nonneg_left (show 1-P.a ≤ 2/3 by linarith only [ha,P.r0]) hk.1
  have he := mul_le_mul_of_nonneg_right P.cost (sq_nonneg P.L)
  linarith only [ht,hr,hm,he,P.rate,sq_nonneg P.c]

theorem small_second (P : Small K) : 41/1000 < P.L := by
  have he : P.E ≤ 546/1000000 := by
    have hl := pow_le_pow_left₀ (by norm_num : (0 : K) ≤ 26/1000) (small_first P).le 2
    linarith only [small_initial_residue P, mul_le_mul_of_nonneg_left hl P.e0,
      pow_le_pow_left₀ P.c0 P.c1.le 2]
  by_contra! h
  have hh : P.H ≤ 20903/100000 := by linarith only [h,small_ten P]
  have hn := small_needed P _ (by norm_num) (by norm_num) hh
  linarith only [hh,hn,he,P.c0]

theorem small_third (P : Small K) : 61/1000 < P.L := by
  have he : P.E ≤ 108/1000*P.c := by
    have hl := pow_le_pow_left₀ (by norm_num : (0 : K) ≤ 41/1000) (small_second P).le 2
    linarith only [small_initial_residue P,mul_le_mul_of_nonneg_left hl P.e0,
      mul_le_mul_of_nonneg_left P.c1.le P.c0,P.c0]
  by_contra! h
  have hh : P.H ≤ 22903/100000 := by linarith only [h,small_ten P]
  have hn := small_needed P _ (by norm_num) (by norm_num) hh
  linarith only [hh,hn,he]

theorem small_eight (P : Small K) : P.B 8 < 510/1000 := by
  have hr := small_prune P 8 (609*unitBox/10000) (by
    norm_num [unitBox]
    linarith only [(small_rate P).2,small_third P])
  have ht : 1000*(fixedLoss (609*unitBox/10000) 8 : K) < 510*unitBox :=
    by exact_mod_cast loss_verified.2.1
  apply lt_of_mul_lt_mul_right _ (unit_positive (K := K)).le
  linarith only [hr,ht]

theorem small_cost (P : Small K) : P.E ≤ 13/1000*P.c := by
  apply P.cost.trans
  rcases P.alt with h|⟨ha,_⟩
  · rw [h,zero_mul,zero_div]
    exact mul_nonneg (by norm_num) P.c0
  have hl := small_third P
  have ht := P.loss 8
  norm_num at ht
  rw [max_eq_right (show 0 ≤ P.L-11*P.k by linarith only [hl,(small_rate P).2])] at ht
  exact eighth_residual P.c P.ρ P.k P.L (P.B 8) P.a P.c0 P.c1.le P.r0
    (by linarith only [ha,P.r0]) (by linarith only [small_eight P]) P.rate hl.le ht

theorem small_high (P : Small K) (hc : 15/10000 ≤ P.c) : P.B 8 < 499/1000 := by
  have hl : 67/1000 < P.L := by
    by_contra! h
    have hh : P.H ≤ 23503/100000 := by linarith only [h,small_ten P]
    have hn := small_needed P _ (by norm_num) (by norm_num) hh
    linarith only [hh,hn,small_cost P,hc]
  have hr := small_prune P 8 (669*unitBox/10000) (by
    norm_num [unitBox]
    linarith only [(small_rate P).2,hl])
  have ht : 1000*(fixedLoss (669*unitBox/10000) 8 : K) < 499*unitBox :=
    by exact_mod_cast loss_verified.2.2
  apply lt_of_mul_lt_mul_right _ (unit_positive (K := K)).le
  linarith only [hr,ht]

theorem small_bound (P : Small K) (β : K)
    (exists_times : ∀ timeCap : K, 8*P.k*billion < timeCap →
      ∃ (D : ℕ → K) (t : K), t ≤ timeCap ∧ (1-(1-P.c)*P.B 8)*billion ≤ D 0 ∧
        D 5 ≤ 668000000 ∧ ∀ i : ℕ, i < 5 → areaStep (D i) (D (i+1)) (2^i*t)
          (8*(billion : K)^2*(1/9-P.c*(1+P.c)/18+P.E-β))) :
    β < 1109/10000 := by
  have hn : 0 ≤ P.B 8 := by linarith only [P.a0,P.rank 8]
  have hcb := mul_nonneg P.c0 hn
  rcases lt_or_ge P.c (15/10000) with hc|hc
  · obtain ⟨D,t,ht,hs,hf,step⟩ := exists_times 9020 (by
      rw [P.rate]
      norm_num [billion]
      linarith only [pow_le_pow_left₀ P.c0 hc.le 2])
    norm_num [billion] at hs
    exact doubling_bound D t _ β _ P.c0 (small_cost P) hf
      (Or.inl ⟨by linarith only [hs,hcb,small_eight P],ht⟩) step
  · obtain ⟨D,t,ht,hs,hf,step⟩ := exists_times 17660 (by
      norm_num [billion]
      linarith only [(small_rate P).2])
    norm_num [billion] at hs
    exact doubling_bound D t _ β _ P.c0 (small_cost P) hf
      (Or.inr ⟨hc,by linarith only [hs,hcb,small_high P hc],ht⟩) step

end CernySynchronizingAndSpectralDescentSystems
