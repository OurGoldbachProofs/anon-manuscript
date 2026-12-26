import TwistCompatibility.Elliptic.Dyadic.RankMasks
import TwistCompatibility.Elliptic.Redei.Sharp

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Boundary (decode decode_mem)
open TwistCompatibility.Elliptic.Dyadic (curveMasks curveMasks_iff common_bit)

theorem negative_two : labels (-2) = decode 118 := by
  have h : oddPlaces (-2) = ∅ := by
    change (Nat.primeFactors 2).erase 2 = ∅
    rw [Nat.prime_two.primeFactors]
    simp
  let : IsEmpty (Place (-2)) :=
    ⟨fun i => Finset.notMem_empty i.val ((congrArg (i.val ∈ ·) h).mp i.property)⟩
  let : Unique (Option (Place (-2))) := ⟨⟨none⟩,fun
    | none => rfl
    | some i => isEmptyElim i⟩
  ext l
  have hd : delta (residue (-2)) l ≠ 1 := (show ∀ t, delta (residue (-2)) t ≠ 1 by decide) l
  rw [labels,mem_possible,decode_mem]
  simp only [full,hd,↓reduceIte,full_iff,linearIndependent_unique_iff]
  have he : ∀ t : Label, (atNew (delta (residue (-2)) t) (qResidue t) ≠ 0 ∨
      two (qResidue t) ≠ 0) ↔ (118 : ℕ).testBit t.val = true := by decide +kernel
  rw [← he]
  constructor
  · rintro ⟨z,hz⟩
    exact (empty_dyadic (oldPrime (-2)) _ _).mp hz
  · intro hz
    exact ⟨0,(empty_dyadic (oldPrime (-2)) _ _).mpr hz⟩

def witness : Descent.Curve := ⟨5920,6845,[5,37]⟩

theorem witness_support :
    oddPlaces (witness.H*witness.K*(witness.H-witness.K)) = {5,37} ∧
    Disjoint witness.ps.toFinset (oddPlaces (-2)) := by
  have h : (witness.H*witness.K*(witness.H-witness.K)).natAbs =
      2^5 * 5^4 * 37^4 := by decide +kernel
  constructor
  · rw [oddPlaces,h,Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
      Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 5),
      Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 37)]
    decide
  · change Disjoint [5,37].toFinset ((Nat.primeFactors 2).erase 2)
    rw [Nat.prime_two.primeFactors]
    decide

theorem witness_rows : Descent.valid witness = true ∧ curveMasks witness = (9,210) := by
  decide +kernel

theorem separated_masks :
    ((curveMasks witness).1 &&& 118) = 0 ∧ ((curveMasks witness).2 &&& 118) = 82 := by
  rw [witness_rows.2]
  decide

def jointRank (r : Fin 2) : Prop :=
  ∃ l ∈ labels (-2), ∃ z ∈ Descent.choices witness,
    Module.finrank Descent.F (Descent.solutions witness l.val z) = r.val

theorem jointRank_iff (r : Fin 2) : jointRank r ↔ r = 1 := by
  have hh : jointRank r ↔ (Dyadic.entry (curveMasks witness) r &&& 118) ≠ 0 := by
    rw [common_bit _ _ (by decide), jointRank,negative_two]
    simp_rw [decode_mem,curveMasks_iff witness_rows.1]
    exact exists_congr fun _ => and_comm
  rw [hh,witness_rows.2]
  fin_cases r <;> decide

/-- The labels refer to arbitrarily large realizing primes, including their real sign. -/
theorem rank_one_realized :
    ∃ l : Label, (∀ N : ℕ, ∃ q > N, Nat.Prime q ∧ q ≠ 2 ∧ q ∉ oddPlaces (-2) ∧
      q % 8 = qResidue l ∧ actual (-2) l q) ∧ ∃ z ∈ Descent.choices witness,
        Module.finrank Descent.F (Descent.solutions witness l.val z) = 1 := by
  obtain ⟨l,hl,hz⟩ := (jointRank_iff 1).mpr rfl
  exact ⟨l,(labels_iff _ _).mp hl,hz⟩

open scoped Classical in
theorem independent_labels {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Label → (↥P → Bit) → Prop) {D : ℤ} (hd : Disjoint P (oddPlaces D)) (l : Label) :
    jointAtPrimes P E D l ↔ (∃ x, E l x) ∧ l ∈ labels D := by
  rw [← joint_iff hp,joint,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    labels,mem_possible]
  constructor
  · rintro ⟨z,he,hf⟩
    exact ⟨⟨_,he⟩,_,hf⟩
  rintro ⟨⟨x,hx⟩,y,hy⟩
  let z (p : ℕ) := if h : p ∈ P then x ⟨p,h⟩ else
    if h : p ∈ oddPlaces D then y ⟨p,h⟩ else 0
  refine ⟨z,?_,?_⟩
  · rwa [show (fun p : ↥P => z p.val) = x by funext p; simp [z,p.property]]
  · have h : (fun p : Place D => z p.val) = y := by
      funext p
      simp [z,p.property,Finset.disjoint_right.mp hd p.property]
    rwa [h]

open scoped Classical in
theorem parity_bound {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : Label → (↥P → Bit) → Prop) {D : ℤ} (hs : Squarefree D)
    (hd : Disjoint P (oddPlaces D)) (he : 5 ≤ (Finset.univ.filter fun l => ∃ x, E l x).card) :
    (if D % 2 = 1 then 3 else 2) ≤ (Finset.univ.filter (jointAtPrimes P E D)).card := by
  split
  · rename_i ho
    let M := Finset.univ.filter fun l => ∃ x, E l x
    have hi : Finset.univ.filter (jointAtPrimes P E D) = M ∩ labels D := by
      ext l
      simp [M,independent_labels hp E hd l]
    rw [hi]
    have hu := Finset.card_union_add_card_inter M (labels D)
    have hs' := six_odd hs ho
    have hu' : (M ∪ labels D).card ≤ 8 := (Finset.card_le_univ _).trans (by decide)
    change 5 ≤ M.card at he
    omega
  exact disjoint_primes hp E hs hd he

def bitRank (r : Fin 2) (l : Label) (z : ↥witness.ps.toFinset → Bit) : Prop :=
  Module.finrank Descent.F (Descent.solutions witness l.val
    ((z ⟨5,by decide⟩).val + 2*(z ⟨37,by decide⟩).val)) = r.val

theorem bitRank_iff (r : Fin 2) (l : Label) :
    (∃ z, bitRank r l z) ↔ ∃ z ∈ Descent.choices witness,
      Module.finrank Descent.F (Descent.solutions witness l.val z) = r.val := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨_,List.mem_range.mpr ?_,hz⟩
    exact (show ∀ a b : Bit, a.val + 2*b.val < 4 by decide) _ _
  rintro ⟨z,hz,h⟩
  have hz' : z < 4 := List.mem_range.mp hz
  let t (p : ↥witness.ps.toFinset) : Bit := if p.val = 5 then (z : Bit) else ((z/2:ℕ) : Bit)
  refine ⟨t,?_⟩
  have he : (t ⟨5,by decide⟩).val + 2*(t ⟨37,by decide⟩).val = z := by
    simp only [t,↓reduceIte,show (37:ℕ) ≠ 5 by decide,ZMod.val_natCast]
    omega
  rwa [bitRank,he]

theorem at_primes (r : Fin 2) :
    (∃ l, jointAtPrimes witness.ps.toFinset (bitRank r) (-2) l) ↔ r = 1 := by
  have hp : ∀ p ∈ witness.ps.toFinset, p.Prime ∧ p ≠ 2 := by decide +kernel
  rw [← jointRank_iff,jointRank]
  simp_rw [independent_labels hp _ witness_support.2,bitRank_iff]
  exact exists_congr fun _ => and_comm

end TwistCompatibility.Elliptic.Redei
