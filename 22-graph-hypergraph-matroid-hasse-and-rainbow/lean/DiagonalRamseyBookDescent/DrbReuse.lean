import Mathlib
import DiagonalRamseyBookDescent.DrbDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace DiagonalRamseyBookDescent

variable {n m e : ℕ} {p δ L M a h s c d x y b D U V E : ℝ}

theorem largeLine (hpage : powerLine e x y D) (hD : 0 < D) {g : SmallColor} (hg : smallSym g)
    {X : Finset ℕ} {k l : ℕ} (bad : ¬ smallGood g X (k+1) (l+1))
    (hc : ticket n m e p L M a h s c d)
    (hx : 0 < x) (hy : 0 < y) (hb : 1 ≤ b)
    (hr : 100000+x ≤ L*100000*x) (hw : 1 ≤ M*b)
    (hd : 0 < δ) (hp : 0 < X.card) (he : (p+δ)*(X.card:ℝ)^2 ≤ redCount g X) :
    δ^(m+1)*(X.card:ℝ)^(e+2) ≤ 100000*D*x^k*(y*b)^l := by
  have h' := scaledPage hc hg hpage hD hx hy hb hr hw (avoidInitial bad)
  rw [mul_pow, ← mul_assoc]
  exact densityBudget hc.2.1 h' hd hp he

theorem upgradeLine (hpage : pageLine x y D) (hD : 0 < D)
    (hc : ticket n n 0 p L M a h s c d)
    (hx : 0 < x) (hy : 0 < y) (hb : 1 ≤ b)
    (hr : 100000+x ≤ L*100000*x) (hw : 1 ≤ M*b)
    (hd : 0 < δ) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hu : x ≤ U^2) (hv : y*b ≤ V^2) (hE : 0 < E)
    (hsz : V ≤ ((1-p-δ)*V-1)*E) (hco : 100000*D ≤ δ^(n+1)*E^2) :
    pageLine U V E := by
  intro g hg X k l
  have vp := zero_lt_one.trans_le hV
  induction l generalizing X with
  | zero =>
    intro bad
    have e : X = ∅ := by
      by_contra h
      exact bad (.inr (smallOne X g false
        (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))))
    rw [e, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hE.le (zero_le_one.trans (one_le_pow₀ hU))) (pow_nonneg vp.le _)
  | succ l ih =>
    intro bad
    by_contra! big
    have elt : E ≤ (X.card:ℝ) := by
      have m := mul_le_mul_of_nonneg_left (one_le_pow₀ hU (n := k)) hE.le
      have e := mul_le_mul_of_nonneg_left (one_le_pow₀ hV (n := l+1))
        (mul_nonneg hE.le (pow_nonneg (zero_le_one.trans hU) k))
      linarith only [m,e,big]
    have pos := hE.trans_le elt
    have sz : V ≤ ((1-p-δ)*V-1)*X.card := by
      have t : 0 ≤ (1-p-δ)*V-1 := by
        by_contra! a'
        exact (mul_neg_of_neg_of_pos a' hE).not_ge (vp.le.trans hsz)
      exact hsz.trans (mul_le_mul_of_nonneg_left elt t)
    have low : ∀ i ∈ X, ((smallNbr g false X i).card:ℝ)*V ≤ X.card := by
      intro i hi
      have child := ih (X := smallNbr g false X i) (by
        rintro (r|bl)
        · exact bad (.inl (smallIncl (smallNbrSub ..) r))
        · exact bad (.inr (smallExtend hg hi bl)))
      rw [pow_succ V, ← mul_assoc] at big
      exact (mul_le_mul_of_nonneg_right child vp.le).trans big.le
    have hpow : powerLine 0 x y D := by simpa using raisePage 0 hpage
    have z := largeLine hpow hD hg bad hc hx hy hb hr hw hd
      (by exact_mod_cast pos) (lowBlueDense vp sz low)
    have u0 := zero_lt_one.trans_le hU
    have b0 := zero_lt_one.trans_le hb
    have bound : 100000*D*x^k*(y*b)^(l+1) ≤
        δ^(n+1)*E^2*(U^2)^k*(V^2)^(l+1) := by gcongr
    rw [Nat.zero_add] at z
    have small := z.trans bound
    have larger := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ big (by positivity) (by decide : (2:ℕ) ≠ 0)) (pow_pos hd (n+1))
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm (l+1), pow_mul,pow_mul] at larger
    linarith only [small,larger]

theorem flipLine (h : pageLine U V E) : pageLine V U E := by
  intro g hg S k l bad
  rw [mul_right_comm]
  exact h _ (swapSymm hg) S l k (swapBad bad)

end DiagonalRamseyBookDescent

#print axioms DiagonalRamseyBookDescent.largeLine
#print axioms DiagonalRamseyBookDescent.upgradeLine
#print axioms DiagonalRamseyBookDescent.flipLine
