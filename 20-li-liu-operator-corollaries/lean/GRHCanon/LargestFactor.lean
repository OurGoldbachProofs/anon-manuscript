module

public import GRHCanon.SmoothHarmonic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.MV
noncomputable section
open Finset

def topPrime (m : ℕ) := m.primeFactors.sup id

def lower (Y m : ℕ) := max Y (topPrime m - 1)

def largePrimes (N Y m : ℕ) := (N/m).primesLE \ (lower Y m).primesLE

variable {N Y m p : ℕ}

theorem large_iff (hm : 0 < m) :
    p ∈ largePrimes N Y m ↔ p.Prime ∧ Y < p ∧ topPrime m ≤ p ∧ m*p ≤ N := by
  rw [largePrimes,mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,
    Nat.le_div_iff_mul_le hm, mul_comm p, lower]
  by_cases hp : p.Prime
  · have := hp.pos
    simp only [hp,and_true,true_and]
    omega
  · simp [hp]

theorem top_product (hm : 0 < m) (hp : p.Prime) (hu : topPrime m ≤ p) :
    topPrime (m*p) = p := by
  apply le_antisymm
  · refine Finset.sup_le fun l hl => ?_
    obtain ⟨hl,hd,_⟩ := Nat.mem_primeFactors.mp hl
    rcases hl.dvd_mul.mp hd with h | h
    · exact le_trans (le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hl,h,hm.ne'⟩)) hu
    · exact Nat.le_of_dvd hp.pos h
  · exact le_sup (f := id) (Nat.mem_primeFactors.mpr
      ⟨hp,dvd_mul_left _ _,(Nat.mul_pos hm hp.pos).ne'⟩)

theorem smooth_subset (N Y : ℕ) : N.smoothNumbersUpTo (Y+1) ⊆ Icc 1 N := by
  intro n hn
  obtain ⟨hu,hm⟩ := Nat.mem_smoothNumbersUpTo.mp hn
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm.1,hu⟩

/-- Remove exactly one largest prime. The weak inequality on the remaining
factors makes the bijection valid also on multiples of the prime's square. -/
theorem large_factor_sum (N Y : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ Icc 1 N, ∑ p ∈ largePrimes N Y m, f (m*p)) =
      ∑ n ∈ Icc 1 N \ N.smoothNumbersUpTo (Y+1), f n := by
  rw [sum_sigma']
  refine sum_bij (fun a _ => a.1 * a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨m,p⟩ h
    obtain ⟨hm,hp⟩ := mem_sigma.mp h
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    obtain ⟨hp,hy,_,hn⟩ := (large_iff hm0).mp hp
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm0 hp.pos,hn⟩,fun h => ?_⟩
    exact (Nat.not_lt_of_ge hy)
      (Nat.mem_smoothNumbers'.mp (Nat.mem_smoothNumbersUpTo.mp h).2 p hp (dvd_mul_left _ _))
  · rintro ⟨m,p⟩ ha ⟨j,l⟩ hb he
    obtain ⟨hm,hp⟩ := mem_sigma.mp ha
    obtain ⟨hj,hl⟩ := mem_sigma.mp hb
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hj0 : 0 < j := (mem_Icc.mp hj).1
    obtain ⟨hp,_,hu,_⟩ := (large_iff hm0).mp hp
    obtain ⟨hl,_,hv,_⟩ := (large_iff hj0).mp hl
    change m*p = j*l at he
    have heq := congrArg topPrime he
    rw [top_product hm0 hp hu,top_product hj0 hl hv] at heq
    change p = l at heq
    subst l
    rw [Nat.eq_of_mul_eq_mul_right hp.pos he]
  · intro n hn
    obtain ⟨hn,hs⟩ := mem_sdiff.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    rw [Nat.mem_smoothNumbersUpTo,Nat.mem_smoothNumbers'] at hs
    have hns : ¬ ∀ p, Nat.Prime p → p ∣ n → p < Y+1 := fun h => hs ⟨hu,h⟩
    push Not at hns
    obtain ⟨l,hp,hd,hy⟩ := hns
    obtain ⟨p,hp',he⟩ := n.primeFactors.exists_mem_eq_sup
      ⟨l,Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩⟩ id
    have htop : topPrime n = p := he
    have hyl : l ≤ topPrime n :=
      le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩)
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hp'
    have hc := Nat.div_mul_cancel hd'
    have hm : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hl hd') hp'.pos
    refine ⟨⟨n/p,p⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.div_le_self _ _).trans hu⟩,
      (large_iff hm).mpr ⟨hp',by change Y < p; omega,?_,hc.le.trans hu⟩⟩,hc⟩
    change topPrime (n/p) ≤ p
    conv => rhs; rw [← htop]
    refine Finset.sup_le fun a ha => le_sup (f := id) ?_
    obtain ⟨ha,hd,_⟩ := Nat.mem_primeFactors.mp ha
    exact Nat.mem_primeFactors.mpr ⟨ha,hd.trans (Nat.div_dvd_of_dvd hd'),hn0⟩

end
end GRHCanon.MV
