module

public import GRHApex.IdealRecurrence
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
namespace IQ
open NumberField Finset

variable (K : Type*) [Field K] [NumberField K] {d : ℕ} (χ : DirichletCharacter ℂ d)

def divSum (n : ℕ) := ∑ k ∈ n.divisors, χ k

theorem shift_sum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ k ∈ n.divisors.image (p * ·), χ k) = χ p * divSum χ n := by
  rw [sum_image (mul_right_injective₀ hp.ne_zero).injOn,divSum,mul_sum]
  simp only [Nat.cast_mul,map_mul]

theorem sum_rec {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    divSum χ (p*n) + χ p * (if p ∣ n then divSum χ (n/p) else 0) =
      (1 + χ p) * divSum χ n := by
  have hu : (p*n).divisors = n.divisors ∪ n.divisors.image (p * ·) := by
    ext k
    simp [Nat.mem_divisors,hn,hp.ne_zero]
    constructor
    · intro hk
      by_cases h : p ∣ k
      · obtain ⟨j,rfl⟩ := h
        exact .inr ⟨j,(mul_dvd_mul_iff_left hp.ne_zero).mp hk,rfl⟩
      · exact .inl ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hk)
    · rintro (h | ⟨j,h,rfl⟩)
      · exact dvd_mul_of_dvd_right h _
      · exact mul_dvd_mul_left _ h
  have hi : (∑ k ∈ n.divisors ∩ n.divisors.image (p * ·), χ k) =
      χ p * (if p ∣ n then divSum χ (n/p) else 0) := by
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd,← shift_sum χ hp]
      congr 1
      have hn' := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos
      ext k
      simp [Nat.mem_divisors,hn,hn'.ne']
      constructor
      · rintro ⟨hk,j,_,rfl⟩
        exact ⟨j,(Nat.dvd_div_iff_mul_dvd hd).mpr hk,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        have hk := (Nat.dvd_div_iff_mul_dvd hd).mp hj
        exact ⟨hk,j,(dvd_mul_left j p).trans hk,rfl⟩
    · rw [ite_eq_right hd,mul_zero]
      apply sum_eq_zero
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_inter.mp hk
      obtain ⟨j,_,rfl⟩ := mem_image.mp hk'
      exact (hd ((dvd_mul_right p j).trans (Nat.mem_divisors.mp hk).1)).elim
  rw [← hi,divSum,hu,sum_union_inter,shift_sum χ hp,add_mul,one_mul]
  rfl

theorem coefficients
    (h : Module.finrank ℚ K = 2)
    (hχ : ∀ p : ℕ, p.Prime → χ p = 0 ∨ χ p = 1 ∨ χ p = -1)
    (he : ∀ p : ℕ, p.Prime → coeff K p = 1 + χ p) :
    ∀ n : ℕ, n ≠ 0 → coeff K n = divSum χ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      have hi : ideals K 1 = {⊤} := by ext; simp [ideals]
      simp [coeff,hi,divSum]
    obtain ⟨p,hp,j,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hj := right_ne_zero_of_mul hn
    have hl : j < p*j := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hj)
    have hr := recurrence K h hp (χ p) (hχ p hp) (he p hp) j
    rw [ih j hl hj] at hr
    have hb := sum_rec χ hp hj
    by_cases hx : p ∣ j
    · have hi := ih (j/p) (lt_of_le_of_lt (Nat.div_le_self _ _) hl)
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hx) hp.pos).ne'
      rw [ite_eq_left hx,hi] at hr
      rw [ite_eq_left hx] at hb
      exact add_right_cancel (hr.trans hb.symm)
    · rw [ite_eq_right hx] at hr hb
      exact add_right_cancel (hr.trans hb.symm)

/-- Only the first coefficient at each rational prime is required. -/
theorem factorization [NeZero d]
    (h : Module.finrank ℚ K = 2)
    (hχ : ∀ p : ℕ, p.Prime → χ p = 0 ∨ χ p = 1 ∨ χ p = -1)
    (he : ∀ p : ℕ, p.Prime → coeff K p = 1 + χ p)
    (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * χ.LFunction s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs,χ.LFunction_eq_LSeries hs,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) (χ.LSeriesSummable_of_one_lt_re hs)]
  apply LSeries_congr
  intro n hn
  change coeff K n = _
  rw [coefficients K χ h hχ he n hn, LSeries.convolution_def,divSum]
  simp only [Pi.one_apply,one_mul]
  exact (Nat.sum_divisorsAntidiagonal' (fun _ j => χ j)).symm

end IQ
end
end GRHApex
