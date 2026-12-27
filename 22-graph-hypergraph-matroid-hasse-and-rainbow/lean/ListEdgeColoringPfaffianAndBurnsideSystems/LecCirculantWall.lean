import ListEdgeColoringPfaffianAndBurnsideSystems.LecCirculantMatching
import ListEdgeColoringPfaffianAndBurnsideSystems.LecFrobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Circulant.Power


variable {n p k m d : ℕ} [NeZero n] [Fact p.Prime]
variable {E : Type} [Fintype E]

/-- Once a positive-characteristic power has no constant term, it cannot
contribute to any squarefree full-edge coefficient. -/
theorem no_squarefree (P : MvPolynomial E (ZMod p)) (h₀ : MvPolynomial.constantCoeff P = 0)
    {a : ℕ} (ha : p ≤ a) :
    (P ^ a).coeff (Sign.squarefree E) = 0 := by
  rw [← Nat.add_sub_of_le ha, pow_add]
  rw [MvPolynomial.as_sum P,sum_pow_char p,Finset.sum_mul,MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [MvPolynomial.monomial_pow,MvPolynomial.coeff_monomial_mul']
  split
  next h =>
    have he : u = 0 := by
      ext i
      have hi := h i
      rw [Finsupp.smul_apply,smul_eq_mul,Sign.squarefree_apply] at hi
      rw [Finsupp.zero_apply]
      by_contra hn
      have hge := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hn)
      have hp := (Fact.out : Nat.Prime p).two_le
      omega
    rw [MvPolynomial.constantCoeff_eq] at h₀
    exact (MvPolynomial.mem_support_iff.mp hu (he.symm ▸ h₀)).elim
  rfl

omit [NeZero n] in
theorem large_half (hn : n = p ^ k) (hk : 2 ≤ k) (ho : Odd n) :
    p ≤ (n - 1) / 2 := by
  have h := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hk
  rw [← hn,pow_two] at h
  have hp := (Fact.out : Nat.Prime p).two_le
  have h₂ := Nat.mul_le_mul_right p hp
  obtain ⟨i,hi⟩ := ho
  omega

/-- For a cyclic group of odd prime-power order with exponent at least two,
the squarefree Pfaffian coefficient vanishes for every skew difference kernel
with zero constant coefficients. -/
theorem cyclic_pf_vanish (hn : n = p ^ k) (hk : 2 ≤ k) (ho : Odd n)
    (J : Anti.I m ≃ Option (Fin d)) (e : Anti.I m ≃ NZ n)
    (w : ZMod n → MvPolynomial E (ZMod p)) (hz : w 0 = 0)
    (hw : ∀ z, w (-z) = -w z) (hc : ∀ z, MvPolynomial.constantCoeff (w z) = 0) :
    (pf J e w).coeff (Sign.squarefree E) = 0 := by
  have hs : ∑ z, w z = 0 := by
    have hh : -(∑ z, w z) = ∑ z, w z := by
      conv_rhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) w]
      simp [hw]
    have h₂ : (2 : ZMod p) ≠ 0 := by
      have hp := (Fact.out : Nat.Prime p).two_le
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have he := Nat.le_of_dvd (by decide : 0 < 2) hd
      have ht : p = 2 := by omega
      have heven : Even n := by
        rw [hn,ht]
        exact Even.pow_of_ne_zero (by decide : Even 2) (by omega)
      exact (Nat.not_even_iff_odd.mpr ho) heven
    have h₂' : (2 : MvPolynomial E (ZMod p)) ≠ 0 := by
      intro he
      apply h₂
      have h' := congrArg MvPolynomial.constantCoeff he
      simpa only [map_ofNat,map_zero] using h'
    apply mul_left_cancel₀ h₂'
    rw [mul_zero,two_mul,← neg_eq_iff_add_eq_zero]
    exact hh
  let Q := ∑ z : ZMod n, (z.val : MvPolynomial E (ZMod p)) * w z
  have hQ : MvPolynomial.constantCoeff Q = 0 := by simp [Q,hc]
  have hsq : pf J e w ^ 2 = (Q ^ ((n-1)/2)) ^ 2 := by
    rw [pf_sq J e w hz hw, cofactor_prime_power hn w hs, ← pow_mul]
    rw [show (n-1)/2*2 = n-1 by obtain ⟨a,ha⟩ := ho; omega]
  have he := no_squarefree Q hQ (large_half hn hk ho)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h <;> simp [h,he]

end Lec.Circulant.Power

