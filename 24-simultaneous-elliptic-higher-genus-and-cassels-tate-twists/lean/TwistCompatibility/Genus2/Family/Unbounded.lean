import TwistCompatibility.Genus2.Family.Arithmetic
import TwistCompatibility.Genus2.Family.Deletion

noncomputable section
namespace TwistCompatibility.Genus2.Family

open Module Finset

local notation "𝔹" => ZMod 2

theorem arbitrary_size (n : ℕ) : ∃ L : Finset ℕ, Primes L ∧ L.card = n := by
  have h := Nat.infinite_setOfPred_prime_and_modEq (q := 4) (a := 3) (by decide) (by decide)
  obtain ⟨L,hL,hc⟩ := h.exists_subset_card_eq n
  exact ⟨L,fun _ hp => hL hp,hc⟩

theorem unbounded_parameters (n : ℕ) :
    ∃ L : Finset ℕ, Primes L ∧ n ≤ L.card ∧ 1 < height L ∧ IsSquare (height L) ∧
      ∀ p ∈ L, p ∣ height L - 1 := by
  obtain ⟨L,h,hc⟩ := arbitrary_size (n+1)
  have hn : L.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨L,h,by omega,height_gt h,height_square h hn,fun _ hp => collision h hp⟩

def realizes (p h : ℕ) [Fact p.Prime] (d : ℤ) {m : ℕ} (M : Submodule 𝔹 (Fiber m)) : Prop :=
  ∃ hk : m = 2, ∃ n : Bool → 𝔹, ∀ x, x ∈ (hk ▸ M : Submodule 𝔹 (Fiber 2)) ↔ localRule p h d n x

variable {L : Finset ℕ} {d : ℤ}

theorem local_contribution (h : Primes L) {p : ℕ} [Fact p.Prime] (hp : p ∈ L)
    (hd : ¬p ∣ d.natAbs) {m : ℕ} {M : Submodule 𝔹 (Fiber m)}
    (hm : realizes p (height L) d M) : surplus M = 1 := by
  obtain ⟨hk,n,hm⟩ := hm
  subst m
  exact (one_surplus h hp d hd n hm).2

variable {ι U : Type} {k : ι → ℕ} {M : ∀ i, Submodule 𝔹 (Fiber (k i))} {S : Finset ι}

/-- Distinct primes use distinct local summands. The only arithmetic input at an
untouched prime is the split/nonsplit equation, for either depth parity. -/
structure Locations (h : Primes L) (d : ℤ) (M : ∀ i, Submodule 𝔹 (Fiber (k i))) (S : Finset ι) where
  place : ℕ → ι
  inj : Set.InjOn place L
  mem : ∀ p ∈ L, place p ∈ S
  equations : ∀ (p : ℕ) (hp : p ∈ L), ¬p ∣ d.natAbs →
    letI : Fact p.Prime := ⟨(h p hp).1⟩
    realizes p (height L) d (M (place p))

theorem retained {h : Primes L} (A : Locations h d M S) (hd : d ≠ 0) :
    (L \ d.natAbs.primeFactors).card ≤ ∑ i ∈ S, surplus (M i) := by
  classical
  let T := L \ d.natAbs.primeFactors
  have hT : T ⊆ L := sdiff_subset
  have hs : T.image A.place ⊆ S := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact A.mem p (hT hp)
  have hi : Set.InjOn A.place T := A.inj.mono hT
  have he (p : ℕ) (hp : p ∈ T) : surplus (M (A.place p)) = 1 := by
    have hv := hT hp
    let : Fact p.Prime := ⟨(h p hv).1⟩
    have hn : ¬p ∣ d.natAbs := fun hdv => (mem_sdiff.mp hp).2
      (Nat.mem_primeFactors.mpr ⟨(h p hv).1,hdv,Int.natAbs_ne_zero.mpr hd⟩)
    exact local_contribution h hv hn (A.equations p hv hn)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
  rw [sum_image hi, sum_congr rfl he, sum_const, smul_eq_mul, mul_one]

variable [AddCommGroup U] [Module 𝔹 U] [FiniteDimensional 𝔹 U]
variable {loc : ∀ i, U →ₗ[𝔹] Fiber (k i)}

/-- The full Selmer dimension bound allows old prime factors of the twist. -/
theorem finite_loss {h : Primes L} (A : Locations h d M S)
    (hd : Squarefree d.natAbs) {j : ℕ} (hj : d.natAbs.primeFactors.card ≤ j)
    (X : Submodule 𝔹 U) (dim : finrank 𝔹 X = ∑ i ∈ S, k i)
    (ha : ∀ i ∈ S, Admissible (M i)) (hx : ∀ i ∈ S, X.map (loc i) ≤ plane (k i)) :
    L.card - j ≤ finrank 𝔹 (Sel loc M S) := by
  have ht := global_surplus loc M S X dim ha hx
  have hs := retained A (Int.natAbs_ne_zero.mp hd.ne_zero)
  have hc := card_sdiff_add_card_inter L d.natAbs.primeFactors
  have hl := card_le_card (inter_subset_right (s₁ := L) (s₂ := d.natAbs.primeFactors))
  exact (show L.card - j ≤ _ by omega).trans
    (hs.trans (ht.trans (Submodule.finrank_mono inf_le_left)))

/-- Deleting a new prime gives the same lower bound for excess after the
four torsion directions have been subtracted. -/
theorem fresh_product [DecidableEq ι] {h : Primes L} {q : ι}
    (D : Deletion loc M S q) (A : Locations h d M (S.erase q))
    (hd : d ≠ 0) (hf : ∀ p ∈ L, ¬p ∣ d.natAbs)
    (X : Submodule 𝔹 U) (hU : X ≤ LinearMap.ker (D.valuation.comp (loc q)))
    (dim : finrank 𝔹 X = ∑ i ∈ S.erase q, k i)
    (ha : ∀ i ∈ S.erase q, Admissible (M i)) (hx : ∀ i ∈ S.erase q, X.map (loc i) ≤ plane (k i)) :
    L.card ≤ finrank 𝔹 (Sel loc M S) - 4 := by
  have he : L \ d.natAbs.primeFactors = L := by
    ext p
    rw [mem_sdiff]
    exact ⟨And.left, fun hp => ⟨hp, fun h' => hf p hp (Nat.dvd_of_mem_primeFactors h')⟩⟩
  have hs := retained A hd
  rw [he] at hs
  have hh := D.improved X hU dim ha hx
  omega

end TwistCompatibility.Genus2.Family
