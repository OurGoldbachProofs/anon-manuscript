import CernySynchronizingAndSpectralDescentSystems.CsaCoverage

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def credit (x h : K) : K :=
  36*(unitBox-x)*((max 0 (unitBox/4-h))^2-(max 0 (unitBox/6-h))^2)

-- All lengths, proportions and ranks have been multiplied by unitBox.
structure Profile (K : Type) [Field K] [LinearOrder K] where
  x : K
  y : K
  s : K
  k : K
  a : K
  g : K
  H : K
  B : ℕ → K
  E : K
  k0 : 0 ≤ k
  a0 : 0 < a
  a2 : 2*a ≤ unitBox
  init : B 0 = unitBox
  speed : s ≤ 2*k+g
  ceiling : H ≤ 2*s+g
  rank : ∀ i, a ≤ B i
  low : ∀ i : ℕ, B i < 2*a → H ≤ s+i*k+g
  loss : ∀ i : ℕ, 4*y*(max 0 (s-(i+3)*k))^3 ≤ 3*k*(B i-a)*unitBox^2
  prune : ∀ (i : ℕ) (b z p : K), B i ≤ b → 0 ≤ z → z ≤ max 0 (s-(i+3)*k) →
    0 ≤ p → p ≤ b → p ≤ 2*z → B (i+1)*b ≤ b*b-p*(2*b+2*z-unitBox-p)
  mean : 3*a = unitBox+y
  scale : 2*unitBox*k = x^2
  gap : 2*unitBox^2*g = 2*x^2*unitBox+(unitBox^2-x^2)*(unitBox-2*a)
  first : E ≤ y*(6*s)
  second : (unitBox : K)^2*E ≤ y*((unitBox-y)*unitBox^2+(5*unitBox+y)*x^2)
  needed : ∀ h, H ≤ h →
    4*x*(unitBox+x)*unitBox+x*(2*unitBox-5*x)^2+credit x h ≤
    4*(unitBox-x)*E+19*(unitBox/1250)*unitBox^2

theorem ceil_mul (x n : ℕ) (hn : 0 < n) : x ≤ n*topDiv x n := by
  have h := Nat.lt_mul_div_succ (x+n-1) hn
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold topDiv
  omega

theorem cast_cut (m n : ℕ) :
    ((↑(m-n) : K)) = max 0 ((m : K)-n) := by
  rcases le_total n m with hn|hm
  · rw [Nat.cast_sub hn,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hn))]
  · rw [Nat.sub_eq_zero_of_le hm,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hm))]

theorem cast_credit (c h : ℕ) (hc : c ≤ unitBox) :
    (gainBox c h : K) = credit (c : K) h := by
  have hq : ((↑(unitBox/4 : ℕ)) : K) = unitBox/4 := by norm_num [unitBox]
  have ht : ((↑(unitBox/6 : ℕ)) : K) = unitBox/6 := by norm_num [unitBox]
  have hh : (unitBox/6-h)^2 ≤ (unitBox/4-h)^2 := Nat.pow_le_pow_left (by omega) _
  unfold gainBox credit
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hc,Nat.cast_sub hh,
    Nat.cast_pow,Nat.cast_pow,cast_cut,cast_cut,hq,ht]
  norm_num

theorem shrink_round (b z : ℕ) (Y : K) (bpos : (0 : K) < b)
    (step : ∀ p : K, 0 ≤ p → p ≤ b → p ≤ 2*z →
      Y*b ≤ (b : K)*b-p*(2*b+2*z-unitBox-p)) :
    Y ≤ stepBox b z := by
  let t := 2*b+2*z-unitBox
  let p := min (2*z) (min b (t/2))
  let d := p*(t-p)/b
  have hp : p ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hp' : p ≤ 2*z := min_le_left _ _
  have hpt : p ≤ t := (min_le_right _ _).trans
    ((min_le_right _ _).trans (by omega))
  have bound := step p (Nat.cast_nonneg _)
    (Nat.cast_le.mpr hp) (by exact_mod_cast hp')
  have hd : (d : K)*b ≤ (p : K)*(2*b+2*z-unitBox-p) := by
    have h0 : (d : K)*b ≤ (p : K)*((t : K)-p) := by
      rw [← Nat.cast_sub hpt]
      exact_mod_cast Nat.div_mul_le_self (p*(t-p)) b
    by_cases hh : unitBox ≤ 2*b+2*z
    · unfold t at h0
      rw [Nat.cast_sub hh] at h0
      push_cast at h0
      exact h0
    · have ht : t = 0 := by unfold t; omega
      have hp0 : p = 0 := by omega
      rw [hp0,Nat.cast_zero,zero_mul] at h0 ⊢; exact h0
  have ht : Y ≤ (b : K)-d := by
    apply le_of_mul_le_mul_right _ bpos
    linarith only [bound,hd]
  change _ ≤ (↑(b-d) : K)
  rw [cast_cut]
  exact ht.trans (le_max_right _ _)

theorem prune_bound (P : Profile K) (i b z : ℕ)
    (hb : P.B i ≤ b) (hz : (z : K) ≤ max 0 (P.s-(i+3)*P.k)) :
    P.B (i+1) ≤ stepBox b z := by
  apply shrink_round b z _ (P.a0.trans_le ((P.rank i).trans hb))
  exact fun p => P.prune i b z p hb (Nat.cast_nonneg _) hz

end CernySynchronizingAndSpectralDescentSystems
