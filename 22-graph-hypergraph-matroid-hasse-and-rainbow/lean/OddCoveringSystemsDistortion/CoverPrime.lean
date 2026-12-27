import Mathlib
import OddCoveringSystemsDistortion.CoverSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

def arrange (ps : List ℕ) (e : ℕ → ℕ) (d : ℕ → ℚ) : List Stage :=
  (ps.map (fun p => (p, e p, d p))).reverse

def sortedPrimes (N : ℕ) : List ℕ := N.primeFactors.sort (· ≤ ·)

theorem sortedPrimes_order (N : ℕ) : (sortedPrimes N).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

theorem sortedPrimes_mem {N p : ℕ} : p ∈ sortedPrimes N ↔ p.Prime ∧ p ∣ N ∧ N ≠ 0 := by
  rw [sortedPrimes, Finset.mem_sort, Nat.mem_primeFactors]

theorem period_factor {L : List Class} {p : ℕ} (hp : p.Prime) (hd : p ∣ period L) :
    ∃ c ∈ L, p ∣ c.2 := by
  induction L with
  | nil => exact False.elim (hp.ne_one (Nat.eq_one_of_dvd_one hd))
  | cons c L ih =>
    rcases hp.dvd_lcm.mp hd with h | h
    · exact ⟨c,List.mem_cons_self,h⟩
    · obtain ⟨b,hb,hb'⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

theorem sizeQ_map (ps : List ℕ) (e : ℕ → ℕ) (d : ℕ → ℚ) :
    sizeQ (ps.map (fun p => (p, e p, d p))) = (ps.map (fun p => p ^ e p)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, sizeQ, ih, List.map_cons, List.prod_cons, mul_comm]

theorem sizeQ_arrange (N : ℕ) (e : ℕ → ℕ) (d : ℕ → ℚ) :
    sizeQ (arrange (sortedPrimes N) e d) = ∏ p ∈ N.primeFactors, p ^ e p := by
  rw [arrange, ← List.map_reverse, sizeQ_map, List.map_reverse, List.prod_reverse,
    sortedPrimes, ← List.prod_toFinset (fun p => p ^ e p) (Finset.sort_nodup _ (· ≤ ·)),
    Finset.sort_toFinset]

theorem period_arrange {N : ℕ} (hN : N ≠ 0) (d : ℕ → ℚ) :
    sizeQ (arrange (sortedPrimes N) N.factorization d) = N := by
  rw [sizeQ_arrange, ← Nat.prod_primeFactors_pow_factorization hN]

theorem block_coprime {p : ℕ} (hp : p.Prime) {ps : List ℕ}
    (h : ∀ q ∈ ps, Nat.Prime q ∧ p ≠ q) (e : ℕ → ℕ) (d : ℕ → ℚ) :
    Nat.Coprime p (sizeQ (ps.map (fun q => (q, e q, d q)))) := by
  induction ps with
  | nil => exact Nat.coprime_one_right _
  | cons q ps ih =>
    obtain ⟨hq,hne⟩ := h q List.mem_cons_self
    rw [List.map_cons, sizeQ, Nat.coprime_mul_iff_right]
    exact ⟨ih (fun r hr => h r (List.mem_cons_of_mem _ hr)),
      ((Nat.coprime_primes hp hq).mpr hne).pow_right _⟩

theorem valid_order (ps : List ℕ) (e : ℕ → ℕ) (d : ℕ → ℚ)
    (hs : ps.Pairwise (· > ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 0 < e p ∧ 0 < d p ∧ d p ≤ 1/2) :
    Valid (ps.map (fun p => (p, e p, d p))) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    have hx := fun q (h : q ∈ ps) => hp q (List.mem_cons_of_mem p h)
    obtain ⟨pp,pe,pd,pd'⟩ := hp p List.mem_cons_self
    rw [List.map_cons]
    exact valid_cons.mpr ⟨pp,pe,pd,pd',(block_coprime pp
      (fun q hq => ⟨(hx q hq).1, ne_of_gt (h₁ q hq)⟩) e d).pow_left _, ih h₂ hx⟩

theorem valid_arrange (ps : List ℕ) (e : ℕ → ℕ) (d : ℕ → ℚ)
    (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, p.Prime ∧ 0 < e p ∧ 0 < d p ∧ d p ≤ 1/2) :
    Valid (arrange ps e d) := by
  rw [arrange, ← List.map_reverse]
  exact valid_order _ _ _ (List.pairwise_reverse.mpr hs) (fun p h => hp p (List.mem_reverse.mp h))

theorem arbitrary_period {N : ℕ} (hn : N ≠ 0) (d : ℕ → ℚ)
    (hd : ∀ p ∈ N.primeFactors, 0 < d p ∧ d p ≤ 1/2) :
    Valid (arrange (sortedPrimes N) N.factorization d) := by
  apply valid_arrange _ _ _ (sortedPrimes_order _)
  intro p h
  obtain ⟨pp,hp,_⟩ := sortedPrimes_mem.mp h
  exact ⟨pp,pp.factorization_pos_of_dvd hn hp, hd p (Nat.mem_primeFactors.mpr ⟨pp,hp,hn⟩)⟩

theorem arbitrary_certificate {L : List Class} (hp : Proper L) (hd : Distinct L)
    {N : ℕ} (hn : N ≠ 0) (hq : ∀ c ∈ L, c.2 ∣ N) (d : ℕ → ℚ)
    (he : ∀ p ∈ N.primeFactors, 0 < d p ∧ d p ≤ 1/2)
    (small : budget momentCost (arrange (sortedPrimes N) N.factorization d) < 1) :
    (uncovered L N).Nonempty := by
  have h := period_arrange hn d
  simpa only [h] using moment_certificate hp hd (arbitrary_period hn d he)
    (fun c hc => by rw [h]; exact hq c hc) small

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.sortedPrimes_order
#print axioms OddCoveringSystemsDistortion.sortedPrimes_mem
#print axioms OddCoveringSystemsDistortion.period_factor
#print axioms OddCoveringSystemsDistortion.sizeQ_map
#print axioms OddCoveringSystemsDistortion.sizeQ_arrange
#print axioms OddCoveringSystemsDistortion.period_arrange
#print axioms OddCoveringSystemsDistortion.block_coprime
#print axioms OddCoveringSystemsDistortion.valid_order
#print axioms OddCoveringSystemsDistortion.valid_arrange
#print axioms OddCoveringSystemsDistortion.arbitrary_period
#print axioms OddCoveringSystemsDistortion.arbitrary_certificate
