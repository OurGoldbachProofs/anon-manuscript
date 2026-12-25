import TwistCompatibility.Genus2.Family.Global

noncomputable section
namespace TwistCompatibility.Genus2.Family

open Finset
local notation "𝔹" => ZMod 2

variable {L : Finset ℕ} {p : ℕ} {d : ℤ}

/-- At the two selected pairs the depths agree, both equal to the valuation of h−1. -/
def depth (L : Finset ℕ) (p : ℕ) (_ : Bool) : 𝔹 := ((height L - 1).factorization p : 𝔹)

def specified (L : Finset ℕ) (p : ℕ) [Fact p.Prime] (d : ℤ) {m : ℕ}
    (M : Submodule 𝔹 (Fiber m)) : Prop :=
  ∃ hk : m = 2, ∀ x, x ∈ (hk ▸ M : Submodule 𝔹 (Fiber 2)) ↔
    localRule p (height L) d (depth L p) x

theorem local_exists (h : Primes L) (hp : p ∈ L) (hd : ¬ p ∣ d.natAbs) :
    letI : Fact p.Prime := ⟨(h p hp).1⟩
    ∃ M : Submodule 𝔹 (Fiber (width p)), Admissible M ∧ specified L p d M := by
  have : Fact p.Prime := ⟨(h p hp).1⟩
  have h3 := (h p hp).2
  have he : width p = 2 := by unfold width; split_ifs <;> omega
  obtain ⟨i,hi⟩ := one_split h hp d hd (depth L p)
  rw [he]
  exact ⟨doublePair i _, doublePair_admissible _ _,rfl,fun x => (hi x).symm⟩

/-- The data on the unselected places are free. Every selected untouched
prime is assigned the exact two-pair space with the actual depth and split status. -/
def localData (h : Primes L) (d : ℤ) (base : LocalData) : LocalData :=
  fun p => if hs : p ∈ L ∧ ¬p ∣ d.natAbs then (local_exists h hs.1 hs.2).choose else base p

theorem prescribed (h : Primes L) (d : ℤ) (base : LocalData)
    (hp : p ∈ L) (hd : ¬p ∣ d.natAbs) :
    letI : Fact p.Prime := ⟨(h p hp).1⟩
    specified L p d (localData h d base p) := by
  rw [localData,dite_eq_left (And.intro hp hd)]
  exact (local_exists h hp hd).choose_spec.2

theorem data_stable (h : Primes L) (d : ℤ) (base : LocalData) {S : Finset ℕ}
    (ha : ∀ p ∈ S, p ∉ L ∨ p ∣ d.natAbs → Admissible (base p)) :
    ∀ p ∈ S, Admissible (localData h d base p) := by
  intro p hp
  rw [localData]
  split
  · rename_i hs
    exact (local_exists h hs.1 hs.2).choose_spec.1
  · rename_i hs
    exact ha p hp (by tauto)

def locations (h : Primes L) (d : ℤ) (base : LocalData) {S : Finset ℕ} (hs : L ⊆ S) :
    Locations h d (localData h d base) S where
  place := id
  inj := Set.injOn_id _
  mem _ hp := hs hp
  equations p hp hd := by
    obtain ⟨hk,he⟩ := prescribed h d base hp hd
    exact ⟨hk, depth L p,he⟩

/-- The full algebraic descent dimension when d can include old primes. -/
def fullDimension (h : Primes L) (d : ℤ) (base : LocalData) : ℕ :=
  systemDimension (places L d) (localData h d base)

/-- The reduced kernel on removing one new prime and its four columns. -/
def reducedExcess (h : Primes L) (d : ℤ) (base : LocalData) (q : ℕ) : ℕ :=
  systemDimension ((places L d).erase q) (localData h d base)

theorem full_bound (h : Primes L) (d : ℤ) (base : LocalData)
    (ha : ∀ p ∈ places L d, p ∉ L ∨ p ∣ d.natAbs → Admissible (base p))
    (hd : Squarefree d) {j : ℕ} (hj : d.natAbs.primeFactors.card ≤ j) :
    L.card - j ≤ fullDimension h d base := by
  have hs : oldPlaces L ⊆ places L d := subset_union_left
  have hr := hs (old_zero L)
  have h2 := hs (old_two L)
  exact finite_loss (locations h d base ((selected h).trans hs))
    (Int.squarefree_natAbs.mpr hd) hj (fixedGlobal (places L d))
    (fixed_dimension _ hr h2) (data_stable h d base ha) (fun p _ => fixed_image _ p)

theorem reduced_bound (h : Primes L) (d : ℤ) (base : LocalData)
    (ha : ∀ p ∈ places L d, p ∉ L ∨ p ∣ d.natAbs → Admissible (base p))
    (hf : Disjoint (oldPlaces L) d.natAbs.primeFactors)
    {q : ℕ} (hq : q ∈ d.natAbs.primeFactors) :
    L.card ≤ reducedExcess h d base q := by
  have hq' : q ∉ oldPlaces L := disjoint_right.mp hf hq
  let S := (places L d).erase q
  have hs : oldPlaces L ⊆ S := by
    intro p hp
    exact mem_erase.mpr ⟨fun h => hq' (h ▸ hp), mem_union_left _ hp⟩
  have hv := retained (locations h d base ((selected h).trans hs))
    (Int.natAbs_ne_zero.mp (Nat.mem_primeFactors.mp hq).2.2)
  have he : L \ d.natAbs.primeFactors = L := by
    ext p
    rw [mem_sdiff]
    exact ⟨And.left,fun hp => ⟨hp,disjoint_left.mp hf (selected h hp)⟩⟩
  rw [he] at hv
  exact hv.trans (system_estimate S (hs (old_zero L)) (hs (old_two L)) _
    (data_stable h d base fun p hp => ha p (mem_of_mem_erase hp)))

end TwistCompatibility.Genus2.Family
