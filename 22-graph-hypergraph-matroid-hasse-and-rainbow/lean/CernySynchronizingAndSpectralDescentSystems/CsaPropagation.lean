import CernySynchronizingAndSpectralDescentSystems.CsaProfile

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CernySynchronizingAndSpectralDescentSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem loss_bound (P : Profile K) (i r k a b z : ℕ)
    (hr : (r : K) ≤ P.y) (hk : P.k ≤ k) (ha : (a : K) ≤ P.a)
    (hb : P.B i ≤ b) (hz : (z : K) ≤ max 0 (P.s-(i+3)*P.k)) :
    4*r*z^3 ≤ 3*k*(b-a)*unitBox^2 := by
  have hab : a ≤ b := Nat.cast_le.mp (ha.trans ((P.rank i).trans hb))
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : K) ≤ 4))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 3)
    (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (by norm_num) ((Nat.cast_nonneg _).trans hr))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : K) ≤ 3))
    (sub_le_sub hb ha) (sub_nonneg.mpr (P.rank i)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have ht := h1.trans ((P.loss i).trans (mul_le_mul_of_nonneg_right h2
    (sq_nonneg (unitBox : K))))
  rw [← Nat.cast_sub hab] at ht
  exact_mod_cast ht

theorem propagate (P : Profile K) (C r l L k a g base rhs : ℕ)
    (hr : (r : K) ≤ P.y) (hl : (l : K) ≤ P.s) (hL : P.s ≤ L)
    (hk : P.k ≤ k) (ha : (a : K) ≤ P.a) (hg : P.g ≤ g)
    (area : ∀ h : ℕ, P.H ≤ h → base + gainBox C h ≤ rhs)
    (fuel i b h : ℕ) (hb : P.B i ≤ b) (hh : P.H ≤ h) :
    iterateBox C r l L k a g base rhs fuel i b h = false := by
  induction fuel generalizing i b h with
  | zero => rfl
  | succ fuel ih =>
    let z := l-(i+3)*k
    let H := if b < 2*a then min h (L+i*k+g) else h
    have hab : a ≤ b := Nat.cast_le.mp (ha.trans ((P.rank i).trans hb))
    have hz : (z : K) ≤ max 0 (P.s-(i+3)*P.k) := by
      unfold z
      rw [cast_cut]
      apply max_le_max le_rfl
      apply sub_le_sub hl
      push_cast
      exact mul_le_mul_of_nonneg_left hk (add_nonneg (Nat.cast_nonneg _) (by norm_num))
    have hH : P.H ≤ H := by
      unfold H
      split
      next hlt =>
        have he : (b : K) < 2*a := by exact_mod_cast hlt
        have hi := hb.trans_lt (he.trans_le (mul_le_mul_of_nonneg_left ha (by norm_num)))
        have hm := (P.low i hi).trans (add_le_add (add_le_add hL
          (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg i))) hg)
        rw [Nat.cast_min]
        apply le_min hh
        push_cast
        exact hm
      next => exact hh
    have hloss := loss_bound P i r k a b z hr hk ha hb hz
    have harea := area H hH
    rw [iterateBox]
    simp only [z,H] at hloss harea
    simp only [hab.not_gt,hloss.not_gt,harea.not_gt,↓reduceIte]
    by_cases hzero : z = 0
    · unfold z at hzero; rw [hzero,ite_eq_left (by rfl)]
    unfold z at hzero
    simp only [hzero,↓reduceIte]
    exact ih (i+1) _ H (prune_bound P i b z hb hz) hH

end CernySynchronizingAndSpectralDescentSystems
