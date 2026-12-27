module
public import CubicTwistsAndSumOfTwoCubes.CtcPrimitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace CubicTwistsAndSumOfTwoCubes

lemma nat_cube {m : ℕ} (h : ∀ p : ℕ, p.Prime → 3 ∣ m.factorization p) :
    ∃ z : ℕ, m = z^3 := by
  by_cases hm : m = 0
  · exact ⟨0,by simp [hm]⟩
  refine ⟨∏ p ∈ m.primeFactors, p^(m.factorization p/3), ?_⟩
  rw [← Finset.prod_pow]
  exact (Nat.prod_primeFactors_pow_factorization hm).trans (Finset.prod_congr rfl
    (fun p hp => by rw [← pow_mul,Nat.div_mul_cancel (h p (Nat.prime_of_mem_primeFactors hp))]))

lemma rational_cube {x : ℚ} (h : ∀ p : ℕ, p.Prime → (3:ℤ) ∣ padicValRat p x) :
    ∃ z : ℚ, x = z^3 := by
  have hv (p : ℕ) (hp : p.Prime) :
      3 ∣ x.num.natAbs.factorization p ∧ 3 ∣ x.den.factorization p := by
    have hd := h p hp
    rw [padicValRat_def] at hd
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    have he := Rat.num_or_den_zero_padicVal x hp
    unfold padicValInt at hd he
    omega
  obtain ⟨a,ha⟩ := nat_cube (m := x.num.natAbs) (fun p hp => (hv p hp).1)
  obtain ⟨b,hb⟩ := nat_cube (m := x.den) (fun p hp => (hv p hp).2)
  have he : |x.num| = (a:ℤ)^3 := by rw [← Int.natCast_natAbs,ha]; push_cast; rfl
  have eq := Rat.num_div_den x
  rw [hb] at eq
  rcases abs_choice x.num with he'|he' <;> rw [he'] at he
  · exact ⟨(a:ℚ)/b,by rw [← eq, he, div_pow]; push_cast; rfl⟩
  · refine ⟨-(a:ℚ)/b,?_⟩
    rw [← eq,show x.num = -(a:ℤ)^3 by linarith,div_pow]
    push_cast
    ring

lemma outside_support {d e : ℚ} (hd : d ≠ 0) (he : e ≠ 0) (hn : e-d ≠ 0)
    {q : ℕ} (hp : q.Prime) (hu : padicValRat q (e-d) = 0)
    (hc : (3:ℤ) ∣ padicValRat q e + padicValRat q d) :
    (3:ℤ) ∣ padicValRat q e ∧ (3:ℤ) ∣ padicValRat q d := by
  let : Fact q.Prime := ⟨hp⟩
  by_cases eq : padicValRat q e = padicValRat q d
  · omega
  rw [sub_eq_add_neg] at hn hu
  rw [padicValRat.add_eq_min hn he (neg_ne_zero.mpr hd) (by rwa [padicValRat.neg]),
    padicValRat.neg] at hu
  omega

lemma choose_rotation {d e : ℚ} {n p : ℕ} (hs : single p n)
    (hd : d ≠ 0) (he : e ≠ 0) (hn : e-d=n) (hw : ∃ w : ℚ, e*d=w^3) :
    (∃ z : ℚ, d/e=z^3) ∨ (∃ z : ℚ, -(n:ℚ)/d=z^3) ∨ (∃ z : ℚ, e/n=z^3) := by
  obtain ⟨w,hw⟩ := hw
  have hn0 := (single_free hs).1
  have hc (q : ℕ) (hq : q.Prime) : (3:ℤ) ∣ padicValRat q e + padicValRat q d := by
    let : Fact q.Prime := ⟨hq⟩
    rw [← padicValRat.mul he hd,hw,padicValRat.pow]
    exact dvd_mul_right _ _
  have hv (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : padicValRat q (n:ℚ) = 0 := by
    rw [padicValRat.of_nat,← Nat.factorization_def _ hq]
    rcases hs.2.1 with rfl|rfl <;> simp [Nat.factorization_pow,hs.1.factorization,hne]
  have ho (q : ℕ) (hq : q.Prime) (hne : p ≠ q) :=
    outside_support hd he (by rw [hn];positivity) hq (by rw [hn,hv q hq hne]) (hc q hq)
  have hvp : padicValRat p (n:ℚ) = 1 ∨ padicValRat p (n:ℚ) = 2 := by
    rw [padicValRat.of_nat,← Nat.factorization_def _ hs.1]
    rcases hs.2.1 with rfl|rfl <;> simp [Nat.factorization_pow,hs.1.factorization_self]
  have := hc p hs.1
  have h3 : (3:ℤ) ∣ padicValRat p d - padicValRat p e ∨
      (3:ℤ) ∣ padicValRat p (n:ℚ) - padicValRat p d ∨
      (3:ℤ) ∣ padicValRat p e - padicValRat p (n:ℚ) := by
    have ht : padicValRat p d % 3 = 0 ∨ padicValRat p d % 3 = 1 ∨ padicValRat p d % 3 = 2 := by omega
    rcases hvp with v|v <;> rcases ht with t|t|t <;> omega
  rcases h3 with h|h|h
  · left; apply rational_cube
    intro q hq
    let : Fact q.Prime := ⟨hq⟩
    rw [padicValRat.div hd he]
    by_cases eq : p = q
    · rwa [← eq]
    exact dvd_sub (ho q hq eq).2 (ho q hq eq).1
  · right; left; apply rational_cube
    intro q hq
    let : Fact q.Prime := ⟨hq⟩
    rw [padicValRat.div (neg_ne_zero.mpr (show (n:ℚ) ≠ 0 by positivity)) hd,padicValRat.neg]
    by_cases eq : p = q
    · rwa [← eq]
    rw [hv q hq eq,zero_sub]
    exact dvd_neg.mpr (ho q hq eq).2
  · right; right; apply rational_cube
    intro q hq
    let : Fact q.Prime := ⟨hq⟩
    rw [padicValRat.div he (by positivity)]
    by_cases eq : p = q
    · rwa [← eq]
    rw [hv q hq eq,sub_zero]
    exact (ho q hq eq).1

end CubicTwistsAndSumOfTwoCubes
