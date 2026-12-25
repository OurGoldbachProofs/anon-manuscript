import TwistCompatibility.Elliptic.Redei.Primes

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]


/-- Fundamental discriminant attached to a squarefree radicand. -/
def fundamental (D : ℤ) := if D % 4 = 1 then D else 4*D

theorem abs_signed (l : Label) (q : ℕ) : (signed l q).natAbs = q := by
  unfold signed
  split <;> simp

theorem abs_star (q : ℕ) : (star q).natAbs = q := by
  unfold star
  split <;> simp

theorem squarefree_signed {D : ℤ} (hs : Squarefree D) (l : Label) {q : ℕ}
    (hp : Nat.Prime q) (ho : q ≠ 2) (hn : q ∉ oddPlaces D) :
    Squarefree (D * signed l q) := by
  have hd := Int.squarefree_natAbs.mpr hs
  have hc : D.natAbs.Coprime q := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    intro h
    exact hn (Finset.mem_erase.mpr ⟨ho,Nat.mem_primeFactors.mpr ⟨hp,h,hd.ne_zero⟩⟩)
  rw [← Int.squarefree_natAbs,Int.natAbs_mul,abs_signed,Nat.squarefree_mul hc]
  exact ⟨hd,(Nat.prime_iff.mp hp).squarefree⟩

theorem oddPlaces_signed {D : ℤ} (hd : D ≠ 0) (l : Label) {q : ℕ}
    (hp : Nat.Prime q) (ho : q ≠ 2) :
    oddPlaces (D * signed l q) = insert q (oddPlaces D) := by
  unfold oddPlaces
  rw [Int.natAbs_mul,abs_signed,Nat.primeFactors_mul (by omega) hp.ne_zero,hp.primeFactors]
  ext p
  simp only [Finset.mem_erase, Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]
  grind

theorem odd_product (D : ℤ) : (∏ p ∈ oddPlaces D, star p) % 4 = 1 := by
  have h (p) (hp : p ∈ oddPlaces D) : star p ≡ 1 [ZMOD 4] := by
    have ht := (odd_info D p hp).1.odd_of_ne_two (odd_info D p hp).2
    rw [Nat.odd_iff] at ht
    change star p % 4 = 1 % 4
    unfold star
    split <;> omega
  have e := Int.ModEq.prod (f := star) (g := fun _ => 1) h
  rw [Finset.prod_const_one] at e
  exact e

theorem factorization {D : ℤ} (hs : Squarefree D) :
    fundamental D = deltaOf D * ∏ p ∈ oddPlaces D, star p := by
  have hu := odd_product D
  have hp := Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr hs)
  have nz := (Int.squarefree_natAbs.mpr hs).ne_zero
  have hn : ¬ 2 * 2 ∣ D.natAbs := Nat.squarefree_iff_prime_squarefree.mp
    (Int.squarefree_natAbs.mpr hs) 2 Nat.prime_two
  by_cases h : 2 ∈ D.natAbs.primeFactors
  · have h₂ := (Nat.mem_primeFactors.mp h).2.1
    have he : (∏ p ∈ oddPlaces D, star p).natAbs * 2 = D.natAbs := by
      simp_rw [Int.natAbs_prod,abs_star]
      exact (Finset.prod_erase_mul _ (fun i => i) h).trans hp
    unfold fundamental deltaOf
    split_ifs <;> omega
  · have h₂ : ¬ 2 ∣ D.natAbs := fun hd =>
      h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,nz⟩)
    have he : (∏ p ∈ oddPlaces D, star p).natAbs = D.natAbs := by
      simp_rw [Int.natAbs_prod,abs_star,oddPlaces,Finset.erase_eq_of_notMem h]
      exact hp
    unfold fundamental deltaOf
    split_ifs <;> omega

theorem column_product {D : ℤ} (hs : Squarefree D) (l : Label) {q : ℕ}
    (hp : Nat.Prime q) (ho : q ≠ 2) (hn : q ∉ oddPlaces D) :
    fundamental (D * signed l q) = deltaOf (D * signed l q) *
      (star q * ∏ i : Place D, star (oldPrime D i)) := by
  rw [factorization (squarefree_signed hs l hp ho hn), oddPlaces_signed hs.ne_zero l hp ho,
    Finset.prod_insert hn, Finset.prod_subtype (oddPlaces D) (p := fun i => i ∈ oddPlaces D)
      (fun _ => Iff.rfl)]
  rfl

theorem odd_column_discriminants {D : ℤ} (hs : Squarefree D) (l : Label) {q : ℕ}
    (hp : Nat.Prime q) (ho : q ≠ 2) (hn : q ∉ oddPlaces D)
    (h : deltaOf (D * signed l q) = 1) :
    ∏ i, primeCols (oldPrime D) q i = fundamental (D * signed l q) := by
  rw [column_product hs l hp ho hn,h,one_mul,Fintype.prod_option]
  rfl

theorem even_column_discriminants {D : ℤ} (hs : Squarefree D) (l : Label) {q : ℕ}
    (hp : Nat.Prime q) (ho : q ≠ 2) (hn : q ∉ oddPlaces D) :
    ∏ i, extraCols (oldPrime D) q (deltaOf (D * signed l q)) i =
      fundamental (D * signed l q) := by
  rw [column_product hs l hp ho hn,Fintype.prod_option,Fintype.prod_option,mul_left_comm]
  rfl

end TwistCompatibility.Elliptic.Redei
