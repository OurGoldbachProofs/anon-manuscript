import AffineShiftedStrip.LocalPrimes
namespace AffineShiftedStrip.Singular
open Finset Polynomial
open scoped Classical
noncomputable section
variable {ι : Type*}

def avoid {U : Type*} (S : Finset ι) (D : U → ι → Prop) (u : U) :=
  ∏ i ∈ S, (1 - if D u i then (1:ℝ) else 0)

theorem coprimeError {U : Type*} [Fintype U] (S : Finset ι) (D : U → ι → Prop)
    (j : ι → ℕ) (n : ℕ)
    (counts : ∀ t ⊆ S, (∑ u, if ∀ i ∈ t, D u i then (1:ℝ) else 0) =
      if ∑ i ∈ t, j i ≤ n then (2:ℝ)^(n-∑ i ∈ t, j i) else 0) :
    |(∑ u, avoid S D u) - (2:ℝ)^n * ∏ i ∈ S, (1 - 1/(2:ℝ)^j i)| ≤ 2^S.card := by
  have ind (u : U) (t : Finset ι) :
      (∏ i ∈ t, if D u i then (1:ℝ) else 0) =
       if ∀ i ∈ t, D u i then (1:ℝ) else 0 := by
    rw [prod_ite_zero (p := D u) (f := fun _ => (1:ℝ)),prod_const_one]
  simp only [avoid,prod_sub,prod_const_one,mul_one,ind]
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ S.powerset, (1:ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [← mul_sum, counts t (mem_powerset.mp ht), prod_div_distrib,prod_const_one,
        prod_pow_eq_pow_sum]
      split
      next h =>
        rw [pow_sub₀ _ (by norm_num) h]
        ring_nf
        norm_num
      next h =>
        rw [mul_zero,zero_sub,abs_neg,abs_mul,abs_mul,abs_pow (-1:ℝ),abs_neg,abs_one,one_pow,one_mul,
          abs_of_pos (by positivity),abs_of_pos (by positivity)]
        rw [← mul_div_assoc,mul_one]
        exact (div_le_one (by positivity)).mpr
          (pow_le_pow_right₀ (by norm_num) (le_of_not_ge h))
    _ = _ := by simp

theorem countLower {U : Type*} [Fintype U] (S : Finset ι) (D : U → ι → Prop)
    (j : ι → ℕ) (n : ℕ) (hj : ∀ i, 1 ≤ j i) (hn : 2*S.card+1 ≤ n)
    (counts : ∀ t ⊆ S, (∑ u, if ∀ i ∈ t, D u i then (1:ℝ) else 0) =
      if ∑ i ∈ t, j i ≤ n then (2:ℝ)^(n-∑ i ∈ t, j i) else 0) :
    (2:ℝ)^n/2 ≤ (∑ u, avoid S D u) * ∏ i ∈ S, ratio (2^j i) := by
  let f (i : ι) := ratio (2^j i)
  have hq (i : ι) : (2:ℝ) ≤ 2^j i := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hj i)
  have fp (i : ι) : 0 ≤ f i := zero_le_one.trans (ratio_ge (hq i))
  have upper : ∏ i ∈ S, f i ≤ (2:ℝ)^S.card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun i _ => fp i) (fun i _ => ?_)
    unfold f ratio
    exact (div_le_iff₀ (by linarith [hq i])).mpr (by linarith [hq i])
  have ident : (∏ i ∈ S, (1-1/(2:ℝ)^j i))*(∏ i ∈ S, f i) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    have h : 0 < (2:ℝ)^j i - 1 := by linarith [hq i]
    unfold f ratio
    field_simp
  have err := mul_le_mul_of_nonneg_right (abs_le.mp (coprimeError S D j n counts)).1
    (prod_nonneg (s := S) fun i _ => fp i)
  rw [sub_mul,mul_assoc ((2:ℝ)^n),ident,mul_one,neg_mul] at err
  have hsmall : (2:ℝ)^S.card * ∏ i ∈ S, f i ≤ 2^n/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left upper (by positivity)) ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), ← pow_add, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  change _ ≤ _ * ∏ i ∈ S, f i
  linarith only [err,hsmall]

theorem factorSlots (S : Finset ι) (j : ι → ℕ) (hj : ∀ i, 1 ≤ j i)
    (hc : CountBound 2 j S) (g : ℕ) (hd : ∑ i ∈ S, j i ≤ g) (hg : 30 ≤ g) :
    2*S.card+4 ≤ g := by
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h : 4*S.card ≤ ∑ i ∈ S, (j i + (if j i = 1 then 3 else 0) +
      (if j i = 2 then 2 else 0) + (if j i = 3 then 1 else 0)) := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => ?_
    have := hj i
    split_ifs <;> omega
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at h
  omega

variable {K : Type*} [Field K] [Fintype K] (hc : Fintype.card K = 2)
include hc in
theorem countsBinary (P : ι → K[X]) (hi : Function.Injective P) (hm : ∀ i, (P i).Monic)
    (hp : ∀ i, Irreducible (P i)) (n : ℕ) [Fintype (Monics K n)] (t : Finset ι) :
    (∑ u : Monics K n, if ∀ i ∈ t, P i ∣ u.1 then (1:ℝ) else 0) =
      if ∑ i ∈ t, (P i).natDegree ≤ n then (2:ℝ)^(n-∑ i ∈ t, (P i).natDegree) else 0 := by
  have h := monic_multiple n (monic_prod_of_monic t P (fun i _ => hm i))
  rw [natDegree_prod _ _ (fun i _ => (hm i).ne_zero),hc,Nat.cast_ofNat] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro u _
  have he : (∀ i ∈ t, P i ∣ u.1) ↔ (∏ i ∈ t, P i) ∣ u.1 :=
    ⟨prod_dvd_of_coprime (coprime_family hi.injOn (fun i _ => hm i) (fun i _ => hp i)),
      fun hd i hit => (dvd_prod_of_mem P hit).trans hd⟩
  simp only [he]

end
end AffineShiftedStrip.Singular
