import CernySynchronizingAndSpectralDescentSystems.CsaEnvelopes
import CernySynchronizingAndSpectralDescentSystems.CsaCubic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def truncation (h : K) := ((max 0 (1/4-h))^2-(max 0 (1/6-h))^2)/2

structure Small (K : Type) [Field K] [LinearOrder K] where
  c : K
  a : K
  k : K
  L : K
  g : K
  H : K
  E : K
  ρ : K
  B : ℕ → K
  c0 : 0 ≤ c
  c1 : c < 21/10000
  a0 : 332/1000 < a
  r0 : 0 ≤ ρ
  alt : ρ = 0 ∨ (3*a = 1+ρ ∧ g = c^2+(1-c^2)*(1-2*a)/2)
  rate : k = c^2/2
  cap : g ≤ 168/1000
  triple : H ≤ 2*L+g
  init : B 0 = 1
  rank : ∀ i, a ≤ B i
  low : ∀ i : ℕ, B i < 2*a → H ≤ L+i*k+g
  loss : ∀ i : ℕ, 4*ρ*(max 0 (L-(i+3)*k))^3 ≤ 3*k*(B i-a)
  prune : ∀ (i : ℕ) (b z p : K), B i*unitBox ≤ b → 0 ≤ z →
    z ≤ max 0 ((L-(i+3)*k)*unitBox) → 0 ≤ p → p ≤ b → p ≤ 2*z →
    B (i+1)*unitBox*b ≤ b*b-p*(2*b+2*z-unitBox-p)
  e0 : 0 ≤ E
  cost : E ≤ ρ*L/3
  needed : c*(1+c)/18+c*(2-5*c)^2/72 + (1-c)*truncation H ≤ 19/90000+E

theorem tangent_line (h x : K) (lo : 1/6 ≤ x) (hi : x ≤ 1/4) (hh : h ≤ x) :
    (1/4-x)^2/2+(1/4-x)*(x-h) ≤ truncation h := by
  unfold truncation
  rw [max_eq_right (show 0 ≤ 1/4-h by linarith only [hh,hi])]
  by_cases hl : h ≤ 1/6
  · rw [max_eq_right (sub_nonneg.mpr hl)]
    linarith only [sq_nonneg (x-1/6),mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hl)]
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hl))]
    linarith only [sq_nonneg (x-h)]

theorem small_rate (P : Small K) : 0 ≤ P.k ∧ P.k ≤ 2205/1000000000 := by
  rw [P.rate]
  constructor
  · exact div_nonneg (sq_nonneg _) (by norm_num)
  · linarith only [pow_le_pow_left₀ P.c0 P.c1.le 2]

theorem small_gap (P : Small K) : P.g ≤ 168/1000-33/100*P.ρ := by
  rcases P.alt with h|⟨ha,hg⟩
  · simpa only [h,mul_zero,sub_zero] using P.cap
  have hc := pow_le_pow_left₀ P.c0 P.c1.le 2
  rw [hg, show P.a = (1+P.ρ)/3 by linarith only [ha]]
  linarith only [hc,mul_le_mul_of_nonneg_right hc P.r0,P.r0]

theorem small_needed (P : Small K) (x : K)
    (lo : 1/6 ≤ x) (hi : x ≤ 1/4) (hh : P.H ≤ x) :
    108/1000*P.c + (9979/10000)*((1/4-x)^2/2+(1/4-x)*(x-P.H)) ≤ 19/90000+P.E := by
  have ht := tangent_line P.H x lo hi hh
  have ht0 : 0 ≤ (1/4-x)^2/2+(1/4-x)*(x-P.H) :=
    add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hh))
  have hm := mul_le_mul (show 9979/10000 ≤ 1-P.c by linarith only [P.c1])
    ht ht0 (by linarith only [P.c1])
  have hv := pow_le_pow_left₀ (by norm_num : (0 : K) ≤ 195/100)
    (show 195/100 ≤ 2-5*P.c by linarith only [P.c1]) 2
  linarith only [P.needed,hm,mul_le_mul_of_nonneg_left hv P.c0,P.c0,sq_nonneg P.c]

theorem small_first (P : Small K) : 26/1000 < P.L := by
  by_contra! hl
  have hh : P.H ≤ 22/100-33/100*P.ρ := by linarith only [hl,P.triple,small_gap P]
  have h := small_needed P (22/100) (by norm_num) (by norm_num)
    (by linarith only [hh,P.r0])
  linarith only [hh,h,P.cost,mul_le_mul_of_nonneg_left hl P.r0,P.c0,P.r0]

theorem small_prune (P : Small K) (n z : ℕ)
    (cut : (z : K) ≤ (P.L-(n+2)*P.k)*unitBox) :
    P.B n*unitBox ≤ fixedLoss z n := by
  induction n with
  | zero => simp only [fixedLoss,P.init, one_mul,le_refl]
  | succ n ih =>
    rw [Nat.cast_succ] at cut
    have hz : (z : K) ≤ (P.L-(n+3)*P.k)*unitBox := by
      rw [show (n : K)+3 = n+1+2 by ring]
      exact cut
    have hk := mul_nonneg (small_rate P).1 (unit_positive (K := K)).le
    have hb := ih (by linarith only [hz,hk])
    rw [fixedLoss]
    apply shrink_round
    · exact lt_of_lt_of_le (mul_pos (show 0 < P.B n by linarith only [P.a0,P.rank n])
        unit_positive) hb
    · exact fun p => P.prune n _ _ p hb (Nat.cast_nonneg _) (hz.trans (le_max_right _ _))

theorem small_ten (P : Small K) : P.H ≤ P.L + 16803/100000 := by
  have hr := small_prune P 10 (259*unitBox/10000) (by
    norm_num [unitBox]
    linarith only [(small_rate P).2,small_first P])
  have ht : 1000*(fixedLoss (259*unitBox/10000) 10 : K) < 664*unitBox :=
    by exact_mod_cast loss_verified.1
  have hb : P.B 10 < 2*P.a := by
    have h : P.B 10 < 664/1000 := by
      apply lt_of_mul_lt_mul_right _ (unit_positive (K := K)).le
      linarith only [hr,ht]
    linarith only [h,P.a0]
  have hh := P.low 10 hb
  norm_num at hh
  linarith only [hh,P.cap,(small_rate P).2]

end CernySynchronizingAndSpectralDescentSystems
