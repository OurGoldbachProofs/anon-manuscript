import Mathlib
import OddCoveringSystemsDistortion.CoverBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

def supportDelta (p : ℕ) : ℚ :=
  if p = 3 then 28/100 else if p = 5 then 34/100 else if p = 7 then 43/100 else 1/2

def reserve (k : ℕ) : ℚ :=
  if k = 0 then 996/1000 else if k = 1 then 1815/10000 else
    if k = 2 then 4809/100000 else if k = 3 then 1/100 else 0

theorem reserve_nonneg (k : ℕ) : 0 ≤ reserve k := by
  unfold reserve
  split_ifs <;> norm_num

theorem supportDelta_bounds (p : ℕ) : 0 < supportDelta p ∧ supportDelta p ≤ 1/2 := by
  unfold supportDelta
  split_ifs <;> norm_num

theorem support_local {p k : ℕ} (hp : p.Prime) (h : 3+2*k ≤ p) (hk : k < 4) :
    1 / (4 * supportDelta p * (1 - supportDelta p) * ((p : ℚ) - 1)^2) +
    (1 + (3 * (p : ℚ) - 1) / ((1 - supportDelta p) * ((p : ℚ) - 1)^2)) *
      reserve (k+1) ≤ reserve k := by
  by_cases hl : p < 11
  · have he : p = 3 ∨ p = 5 ∨ p = 7 := by
      have : 3 ≤ p := by omega
      interval_cases p <;> first | omega | exact (by decide : ¬ Nat.Prime _) hp |>.elim
    rcases he with rfl | rfl | rfl <;> interval_cases k <;>
      first | omega | norm_num [supportDelta, reserve]
  have hp' : (11:ℚ) ≤ p := by exact_mod_cast (le_of_not_gt hl)
  have hd : supportDelta p = 1/2 := by
    unfold supportDelta
    split_ifs <;> first | omega | rfl
  rw [hd]
  have ha : 1 / (4 * (1/2) * (1-1/2) * ((p : ℚ)-1)^2) ≤ 1/100 := by
    apply (div_le_iff₀ (by nlinarith : 0 < 4 * (1/2) * (1-1/2) * ((p : ℚ)-1)^2)).mpr
    nlinarith
  have hf : 1 + (3 * (p : ℚ) - 1) / ((1-1/2) * ((p : ℚ)-1)^2) ≤ 41/25 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by nlinarith : 0 < (1-1/2) * ((p : ℚ)-1)^2)]
    nlinarith
  refine le_trans (add_le_add ha (mul_le_mul_of_nonneg_right hf (reserve_nonneg _))) ?_
  interval_cases k <;> norm_num [reserve]

theorem support_transfer {L : List Class} (hd : Distinct L)
    (ps : List ℕ) (e : ℕ → ℕ) (k : ℕ) (hk : k + ps.length ≤ 4)
    (hs : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, p.Prime ∧ Odd p ∧ 3 + 2*k ≤ p)
    (t : List Stage) (hv : Valid (arrange ps e supportDelta ++ t)) :
    lossSum L (arrange ps e supportDelta ++ t) ≤ lossSum L t + pairBound t * reserve k := by
  induction ps generalizing t k with
  | nil =>
    simp only [arrange, List.map_nil, List.reverse_nil, List.nil_append] at hv ⊢
    exact le_add_of_nonneg_right (mul_nonneg (pairBound_nonneg hv) (reserve_nonneg k))
  | cons p ps ih =>
    let s : Stage := (p, e p, supportDelta p)
    have he : arrange (p :: ps) e supportDelta ++ t =
        arrange ps e supportDelta ++ s :: t := by simp [arrange, s]
    rw [he] at hv ⊢
    have ht : Valid (s :: t) := valid_right hv
    obtain ⟨pp,op,hl⟩ := hp p List.mem_cons_self
    obtain ⟨hs₁,hs₂⟩ := List.pairwise_cons.mp hs
    simp only [List.length_cons] at hk
    have hq : ∀ q ∈ ps, q.Prime ∧ Odd q ∧ 3 + 2*(k+1) ≤ q := by
      intro q h
      obtain ⟨pq,oq,_⟩ := hp q (List.mem_cons_of_mem p h)
      have he' := hs₁ q h
      refine ⟨pq,oq,?_⟩
      rw [Nat.odd_iff] at op oq
      omega
    apply (ih (k+1) (by omega) hs₂ hq _ hv).trans
    rw [lossSum, pairBound]
    have hpos := pairBound_nonneg (valid_tail ht)
    apply le_trans (add_le_add (add_le_add_right (universal_second hd ht) _)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pairFactor_upper ht)
        hpos) (reserve_nonneg _)))
    apply le_trans _ (add_le_add_right
      (mul_le_mul_of_nonneg_left (support_local pp hl (by omega)) hpos) _)
    dsimp [s]
    exact le_of_eq (by ring)

theorem odd_support {L : List Class} (hp : Proper L) (hd : Distinct L)
    (ho : ∀ c ∈ L, Odd c.2) (hc : Covers L) : 5 ≤ (period L).primeFactors.card := by
  by_contra! h
  let ps := sortedPrimes (period L)
  have hk : 0 + ps.length ≤ 4 := by
    simp only [ps, sortedPrimes, Finset.length_sort, zero_add]
    omega
  have hs : ∀ p ∈ ps, p.Prime ∧ Odd p ∧ 3+2*0 ≤ p := by
    intro p h'
    obtain ⟨pp,hp',_⟩ := sortedPrimes_mem.mp h'
    obtain ⟨c,hc',hm⟩ := period_factor pp hp'
    rcases pp.eq_two_or_odd with he | he
    · subst p
      exact False.elim ((Nat.not_even_iff_odd.mpr (ho c hc')) (even_iff_two_dvd.mpr hm))
    · refine ⟨pp, Nat.odd_iff.mpr he, ?_⟩
      have := pp.two_le
      omega
  have hn := (period_pos hp).ne'
  have hv := arbitrary_period hn supportDelta (fun p _ => supportDelta_bounds p)
  have hu := support_transfer hd ps _ 0 hk (sortedPrimes_order _) hs []
    (by rw [List.append_nil]; exact hv)
  rw [List.append_nil, lossSum, pairBound, one_mul, zero_add] at hu
  have hw := loss_of_cover hp hv (fun _ h' => by rw [period_arrange hn]; exact modulus_dvd_period h') hc
  exact (show ¬(1:ℚ) ≤ reserve 0 by norm_num [reserve]) (hw.trans hu)

theorem static_small_odd :
    (1+1/3+1/9+1/27 : ℚ)*(1+1/5+1/25)*(1+1/7)-1 = 1039/945 ∧
    (1:ℚ) < 1039/945 := by norm_num

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.reserve_nonneg
#print axioms OddCoveringSystemsDistortion.supportDelta_bounds
#print axioms OddCoveringSystemsDistortion.support_local
#print axioms OddCoveringSystemsDistortion.support_transfer
#print axioms OddCoveringSystemsDistortion.odd_support
#print axioms OddCoveringSystemsDistortion.static_small_odd
