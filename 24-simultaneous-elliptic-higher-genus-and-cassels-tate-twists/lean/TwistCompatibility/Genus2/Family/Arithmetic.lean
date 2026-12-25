import TwistCompatibility.Genus2.Family.DoublePair

noncomputable section
namespace TwistCompatibility.Genus2.Family

open Module

local notation "𝔹" => ZMod 2

def period (L : Finset ℕ) : ℕ := L.lcm (fun p => p-1)
def height (L : Finset ℕ) : ℕ := 2 ^ period L

def Primes (L : Finset ℕ) : Prop := ∀ p ∈ L, Nat.Prime p ∧ p % 4 = 3

variable {L : Finset ℕ}

theorem period_pos (h : Primes L) : 0 < period L := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro p hp
  have h2 := (h p hp).1.two_le
  omega

theorem height_gt (h : Primes L) : 1 < height L :=
  one_lt_pow₀ (by decide) (period_pos h).ne'

theorem height_square (h : Primes L) (hne : L.Nonempty) : IsSquare (height L) := by
  obtain ⟨p,hp⟩ := hne
  have h3 := (h p hp).2
  have he : 2 ∣ p-1 := by omega
  obtain ⟨m,hm⟩ := he.trans (Finset.dvd_lcm (f := fun p : ℕ => p-1) hp)
  refine ⟨2^m,?_⟩
  rw [height, period, hm, two_mul, pow_add]

theorem empty_case : height ∅ = 2 ∧ ¬IsSquare (height ∅) := by
  have h : height ∅ = 2 := by simp [height,period]
  refine ⟨h, ?_⟩
  rw [h]
  rintro ⟨m,hm⟩
  rcases le_or_gt 2 m with he | he
  · have : 2*2 ≤ m*m := Nat.mul_le_mul he he
    omega
  · interval_cases m <;> contradiction

theorem collision (h : Primes L) {p : ℕ} (hp : p ∈ L) : p ∣ height L - 1 := by
  have h3 := (h p hp).2
  have hpr := (h p hp).1
  have hc : Nat.Coprime p 2 := hpr.coprime_iff_not_dvd.mpr fun hd =>
    (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) hd)
  have he : p - 1 ∣ period L := Finset.dvd_lcm hp
  obtain ⟨m,hm⟩ := he
  apply (Nat.modEq_iff_dvd' (height_gt h).le).mp
  rw [height, hm, pow_mul]
  simpa using ((Nat.ModEq.pow_card_sub_one_eq_one hpr hc.symm).pow m).symm

theorem odd_not_divide (L : Finset ℕ) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ¬p ∣ height L := by
  have h : ¬p ∣ 2 := fun hd => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  exact hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr h).pow_right _)

theorem disjoint_collisions (h : Primes L) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    ¬(p ∣ height L - 1 ∧ p ∣ height L + 1) := by
  rintro ⟨hm,hp'⟩
  have ht := height_gt h
  have hd := Nat.dvd_sub hp' hm
  rw [show height L + 1 - (height L - 1) = 2 by omega] at hd
  exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

/-- Residues of the three factors outside each colliding pair at the two centers. -/
def exterior (h : ℕ) (d : ℤ) (i : Bool) : ℤ :=
  if i then 2*d * 1 * (1+1) * (1+(h : ℤ))
  else 2*d * (-1) * (-1-1) * (-1-(h : ℤ))

theorem exterior_residue (h : Primes L) {p : ℕ} [Fact p.Prime] (hp : p ∈ L) (d : ℤ) (i : Bool) :
    legendreSym p (exterior (height L) d i) = legendreSym p (if i then 2*d else -(2*d)) := by
  have h3 := (h p hp).2
  have hc : (height L : ZMod p) = 1 := by
    have ht := (Nat.modEq_iff_dvd' (height_gt h).le).mpr (collision h hp)
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr ht.symm
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) hd)
  have he : (exterior (height L) d i : ZMod p) =
      (((if i then 2*d else -(2*d)) * (2:ℤ)^2 : ℤ) : ZMod p) := by
    cases i <;> simp [exterior,hc] <;> ring
  have he' : legendreSym p (exterior (height L) d i) =
      legendreSym p ((if i then 2*d else -(2*d)) * (2:ℤ)^2) :=
    congrArg (quadraticChar (ZMod p)) he
  rw [he',legendreSym.mul,legendreSym.sq_one' p h2,mul_one]

def localRule (p h : ℕ) [Fact p.Prime] (d : ℤ) (n : Bool → 𝔹) (x : Fiber 2) : Prop :=
  x 0 ∈ B ∧ ∀ i, if legendreSym p (exterior h d i) = 1 then unitSum i (x 1) = 0
    else coordinate i (x 0) = n i * unitSum i (x 1)

theorem one_split (h : Primes L) {p : ℕ} [Fact p.Prime] (hp : p ∈ L) (d : ℤ)
    (hd : ¬p ∣ d.natAbs) (n : Bool → 𝔹) :
    ∃ i, ∀ x, localRule p (height L) d n x ↔ x ∈ doublePair i (n (!i)) := by
  have h3 := (h p hp).2
  have hn : (d : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact hd
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) h')
  have hm : ((2*d : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_mul]; exact mul_ne_zero h2 hn
  have he := legendreSym.at_neg (show p ≠ 2 by omega) (2*d)
  rw [ZMod.χ₄_nat_three_mod_four h3] at he
  rcases legendreSym.eq_one_or_neg_one p hm with hs | hs
  · refine ⟨true, fun x => ?_⟩
    simp [localRule, Bool.forall_bool, exterior_residue h hp, he, hs, pair_rule, doubleRule, and_comm]
  · refine ⟨false, fun x => ?_⟩
    simp [localRule, Bool.forall_bool, exterior_residue h hp, he, hs, pair_rule, doubleRule]

theorem one_surplus (h : Primes L) {p : ℕ} [Fact p.Prime] (hp : p ∈ L)
    (d : ℤ) (hd : ¬p ∣ d.natAbs) (n : Bool → 𝔹) {M : Submodule 𝔹 (Fiber 2)}
    (hm : ∀ x, x ∈ M ↔ localRule p (height L) d n x) :
    Admissible M ∧ surplus M = 1 := by
  obtain ⟨i,hi⟩ := one_split h hp d hd n
  have he : M = doublePair i (n (!i)) := by ext x; exact (hm x).trans (hi x)
  rw [he]
  exact ⟨doublePair_admissible _ _,doublePair_surplus _ _⟩

end TwistCompatibility.Genus2.Family
