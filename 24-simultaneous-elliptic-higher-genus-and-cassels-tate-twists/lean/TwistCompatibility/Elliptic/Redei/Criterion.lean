import TwistCompatibility.Elliptic.Redei.Discriminant

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]


def options {V : Type} [DecidableEq V] (A : ι → Bit → V) (Y : ι → Finset Bit) (i : ι) :=
  (Y i).image (A i)

theorem choose_odd (A : ι → Bit → Option ι → Bit) (Y : ι → Finset Bit) :
    RankHall Bit (options A Y) ↔
      ∃ z : ι → Bit, (∀ i, z i ∈ Y i) ∧ (complete (fun i => A i (z i))).rank = Fintype.card ι := by
  rw [← rankHall_iff]
  constructor
  · rintro ⟨v,hv,hr⟩
    choose z hz he using fun i => Finset.mem_image.mp (hv i)
    exact ⟨z,hz,by rwa [funext he]⟩
  · rintro ⟨z,hz,hr⟩
    exact ⟨fun i => A i (z i),fun i => Finset.mem_image_of_mem _ (hz i),hr⟩

theorem choose_even (A : ι → Bit → Option (Option ι) → Bit) (Y : ι → Finset Bit)
    (d : Option (Option ι) → Bit) :
    RankHall Bit (withFixed (options A Y) {d}) ↔
      ∃ z : ι → Bit, (∀ i, z i ∈ Y i) ∧
        (complete (withFixed (fun i => A i (z i)) d)).rank = Fintype.card (Option ι) := by
  rw [← rankHall_iff]
  constructor
  · rintro ⟨v,hv,hr⟩
    choose z hz he using fun i => Finset.mem_image.mp (hv (some i))
    have h : withFixed (fun i => A i (z i)) d = v := by
      funext j; rcases j with _|i
      · exact (Finset.mem_singleton.mp (hv none)).symm
      · exact he i
    exact ⟨z,hz,by rwa [h]⟩
  · rintro ⟨z,hz,hr⟩
    refine ⟨withFixed (fun i => A i (z i)) d,?_,hr⟩
    rintro (_|i)
    · exact Finset.mem_singleton_self _
    exact Finset.mem_image_of_mem _ (hz i)

variable [DecidableEq ι]

def test (p : ι → ℕ) (D : Fin 8) (l : Label) (Y : ι → Finset Bit) :=
  if delta D l = 1 then RankHall Bit (options (oddColumn p D l) Y)
  else RankHall Bit (withFixed (options (extended p D l) Y) {dyadic p D l})

theorem test_iff (p : ι → ℕ) (D : Fin 8) (l : Label) (Y : ι → Finset Bit) :
    test p D l Y ↔ ∃ z : ι → Bit, (∀ i, z i ∈ Y i) ∧ full p D l z := by
  by_cases h : delta D l = 1
  · simp only [test,full,h,↓reduceIte,choose_odd]
  · simp only [test,full,h,↓reduceIte,choose_even]

def shared (D : ℤ) (P : Finset ℕ) (x : ↥P → Bit) (i : Place D) : Finset Bit :=
  if h : i.val ∈ P then {x ⟨i.val,h⟩} else Finset.univ

/-- A finite Hall test for the existence of arbitrarily large primes
satisfying both restrictions. Only the common odd primes are frozen.
The dyadic discriminant column, when present, is always a singleton. -/
theorem criterion {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (E : Label → (↥P → Bit) → Prop) (D : ℤ) (l : Label) :
    jointAtPrimes P E D l ↔ ∃ x, E l x ∧ test (oldPrime D) (residue D) l (shared D P x) := by
  classical
  rw [← joint_iff hp]
  constructor
  · intro h
    obtain ⟨z,he,hz⟩ := (Finset.mem_filter.mp h).2
    refine ⟨(fun i => z i.val),he,(test_iff _ _ _ _).mpr ⟨fun i => z i.val,?_,hz⟩⟩
    intro i
    unfold shared
    split <;> simp
  · rintro ⟨x,he,ht⟩
    obtain ⟨z,hz,hf⟩ := (test_iff _ _ _ _).mp ht
    let a := fun p => if h : p ∈ P then x ⟨p,h⟩ else if h : p ∈ oddPlaces D then z ⟨p,h⟩ else 0
    have h₁ : (fun i : ↥P => a i.val) = x := funext fun i => by simp [a,i.property]
    have h₂ : (fun i : Place D => a i.val) = z := by
      funext i
      by_cases h : i.val ∈ P
      · simpa [a,shared,h,eq_comm] using hz i
      · simp [a,h,i.property]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,by rwa [h₁],by rw [h₂]; exact hf⟩

end TwistCompatibility.Elliptic.Redei
