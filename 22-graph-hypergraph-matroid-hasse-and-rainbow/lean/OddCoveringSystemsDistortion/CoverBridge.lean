import Mathlib
import OddCoveringSystemsDistortion.CoverPrime
import OddCoveringSystemsDistortion.CoverGeometric
import OddCoveringSystemsDistortion.CoverClassicSquarefree

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

variable {L : List Class}

theorem valid_right {u t : List Stage} (hv : Valid (u ++ t)) : Valid t := by
  induction u with
  | nil => exact hv
  | cons s u ih => exact ih (valid_tail hv)

theorem classicCost_nonneg (ps : List ℕ) (hp : ∀ p ∈ ps, 5 ≤ p) : 0 ≤ classicCost ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    obtain ⟨hd,hd'⟩ := classicDelta_bounds p
    have hv : 0 < 1 - classicDelta p := by linarith
    rw [classicCost]
    exact add_nonneg (by unfold classicLoss; positivity)
      (mul_nonneg (classicFactor_nonneg (hp p List.mem_cons_self))
        (ih fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem classic_transfer (hd : Distinct L) (ps : List ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ ps, 5 ≤ p) (t : List Stage)
    (hv : Valid (arrange ps e classicDelta ++ t)) :
    lossSum L (arrange ps e classicDelta ++ t) ≤ lossSum L t + pairBound t * classicCost ps := by
  induction ps generalizing t with
  | nil => simp [arrange, classicCost]
  | cons p ps ih =>
    let s : Stage := (p, e p, classicDelta p)
    have he : arrange (p :: ps) e classicDelta ++ t =
        arrange ps e classicDelta ++ s :: t := by simp [arrange, s]
    rw [he] at hv ⊢
    have ht : Valid (s :: t) := valid_right hv
    have hps := fun q (hq : q ∈ ps) => hp q (List.mem_cons_of_mem p hq)
    have h₁ : stageMass L s t ≤ pairBound t * classicLoss p := universal_second hd ht
    have h₂ : pairFactor s ≤ classicFactor p := pairFactor_upper ht
    apply (ih hps _ hv).trans
    rw [lossSum, pairBound, classicCost]
    apply le_trans (add_le_add (add_le_add_right h₁ _)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h₂ (pairBound_nonneg (valid_tail ht)))
        (classicCost_nonneg ps hps)))
    exact le_of_eq (by ring)

theorem prime_list_cost (hd : Distinct L) {Q : ℕ} (hn : Q ≠ 0)
    (hs : ∀ p ∈ sortedPrimes Q, 5 ≤ p) :
    lossSum L (arrange (sortedPrimes Q) Q.factorization classicDelta) < 1 := by
  have hv := arbitrary_period hn classicDelta (fun p _ => classicDelta_bounds p)
  have hc := classic_transfer hd _ Q.factorization hs [] (by simpa only [List.append_nil])
  rw [List.append_nil, lossSum, pairBound, one_mul, zero_add] at hc
  exact hc.trans_lt (classicCost_lt_one _ (sortedPrimes_order Q)
    (fun p h => ⟨(sortedPrimes_mem.mp h).1, hs p h⟩))

/-- Hough–Nielsen in the coprimality formulation. -/
theorem hough_nielsen (hp : Proper L) (hd : Distinct L)
    (hc : ∀ c ∈ L, Nat.Coprime c.2 6) : ¬Covers L := by
  have hn := (period_pos hp).ne'
  have hs : ∀ p ∈ sortedPrimes (period L), 5 ≤ p := by
    intro p h
    obtain ⟨pp,hp',_⟩ := sortedPrimes_mem.mp h
    obtain ⟨c,hc',hm⟩ := period_factor pp hp'
    have h₆ := pp.coprime_iff_not_dvd.mp ((hc c hc').of_dvd_left hm)
    by_contra! hl
    interval_cases p <;> first | exact (by decide : ¬Nat.Prime _) pp | exact h₆ (by decide)
  have hv := arbitrary_period hn classicDelta (fun p _ => classicDelta_bounds p)
  intro h
  exact (not_le.mpr (prime_list_cost hd hn hs)) (loss_of_cover hp hv
    (fun _ h' => by rw [period_arrange hn]; exact modulus_dvd_period h') h)

theorem two_or_three (hp : Proper L) (hd : Distinct L) (hc : Covers L) :
    ∃ c ∈ L, 2 ∣ c.2 ∨ 3 ∣ c.2 := by
  by_contra! h
  apply hough_nielsen hp hd _ hc
  intro c h'
  rw [show 6 = 2 * 3 from rfl, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (h c h').1).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (h c h').2).symm⟩

theorem divides_squarefree_period (hp : Proper L) (h : ∀ c ∈ L, Squarefree c.2)
    (c : Class) (hc : c ∈ L) :
    c.2 ∣ sizeQ (arrange (sortedPrimes (period L)) (fun _ => 1) sqDelta) := by
  rw [sizeQ_arrange]
  simp only [pow_one]
  have sub := Nat.primeFactors_mono (modulus_dvd_period hc) (period_pos hp).ne'
  exact (Nat.prod_primeFactors_of_squarefree (h c hc)) ▸
    Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub

/-- Balister, Bollobás, Morris, Sahasrabudhe and Tiba, for all odd squarefree moduli. -/
theorem bbmst_squarefree (hp : Proper L) (hd : Distinct L)
    (ho : ∀ c ∈ L, Odd c.2) (hf : ∀ c ∈ L, Squarefree c.2) : ¬Covers L := by
  let ps := sortedPrimes (period L)
  have hs : ∀ p ∈ ps, p.Prime ∧ 3 ≤ p := by
    intro p h
    obtain ⟨pp,hp',_⟩ := sortedPrimes_mem.mp h
    obtain ⟨c,hc,hm⟩ := period_factor pp hp'
    refine ⟨pp, ?_⟩
    rcases pp.eq_two_or_odd with he | hodd
    · subst p
      exact False.elim ((Nat.not_even_iff_odd.mpr (ho c hc)) (even_iff_two_dvd.mpr hm))
    · have := pp.two_le
      omega
  have hv := valid_arrange ps (fun _ => 1) sqDelta (sortedPrimes_order _) (fun p h =>
    ⟨(hs p h).1, Nat.one_pos, sqDelta_bounds (hs p h).2⟩)
  intro h
  exact (not_le.mpr (sqLossTotal L hd ps (sortedPrimes_order _) hs hv))
    (loss_of_cover hp hv (divides_squarefree_period hp hf) h)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.valid_right
#print axioms OddCoveringSystemsDistortion.classicCost_nonneg
#print axioms OddCoveringSystemsDistortion.classic_transfer
#print axioms OddCoveringSystemsDistortion.prime_list_cost
#print axioms OddCoveringSystemsDistortion.hough_nielsen
#print axioms OddCoveringSystemsDistortion.two_or_three
#print axioms OddCoveringSystemsDistortion.divides_squarefree_period
#print axioms OddCoveringSystemsDistortion.bbmst_squarefree
