import TwistCompatibility.Elliptic.Redei.Realize

noncomputable section
namespace TwistCompatibility.Elliptic.Redei
open Matrix Module Submodule
variable {ι : Type} [Fintype ι]


abbrev Place (D : ℤ) := ↥(oddPlaces D)

def oldPrime (D : ℤ) : Place D → ℕ := Subtype.val

theorem odd_info (D : ℤ) (p) (h : p ∈ oddPlaces D) : Nat.Prime p ∧ p ≠ 2 := by
  obtain ⟨hn,hp⟩ := Finset.mem_erase.mp h
  exact ⟨(Nat.mem_primeFactors.mp hp).1,hn⟩

/-- The Rédei matrix, computed from the primes themselves and the
dyadic prime discriminant of the signed product. -/
def actual (D : ℤ) (l : Label) (q : ℕ) :=
  let δ := deltaOf (D*signed l q)
  if δ = 1 then
    (matrix (primeRows (oldPrime D) q) (primeCols (oldPrime D) q)).rank = Fintype.card (Place D)
  else
    (matrix (extraRows (oldPrime D) q) (extraCols (oldPrime D) q δ)).rank =
      Fintype.card (Option (Place D))

theorem actual_iff (D : ℤ) (l : Label) (q : ℕ)
    (hp : Nat.Prime q) (hq : q ≠ 2) (hn : q ∉ oddPlaces D) (hr : q % 8 = qResidue l) :
    actual D l q ↔ full (oldPrime D) (residue D) l (assignment (oldPrime D) l q) := by
  let : Fact q.Prime := ⟨hp⟩
  have h₁ : ∀ i, Nat.Prime (oldPrime D i) := fun i => (odd_info D _ i.property).1
  have h₂ : ∀ i, oldPrime D i ≠ 2 := fun i => (odd_info D _ i.property).2
  have h₃ : ∀ i, oldPrime D i ≠ q := fun i e => hn (e ▸ i.property)
  unfold actual full
  rw [← delta_signed D hr]
  dsimp only
  split
  · rename_i h
    rw [odd_matrix _ _ _ h₁ h₂ h₃ hq hr h]
  · rename_i h
    rw [even_matrix _ _ _ h₁ h₂ h₃ hq hr h]

/-- The common assignment may include any number of shared primes. -/
def jointAtPrimes (P : Finset ℕ) (E : Label → (↥P → Bit) → Prop) (D : ℤ) (l : Label) :=
  ∀ N : ℕ, ∃ q > N, Nat.Prime q ∧ q ≠ 2 ∧ q ∉ P ∪ oddPlaces D ∧ q % 8 = qResidue l ∧
    E l (fun i => symbol (signed l q) i.val) ∧ actual D l q

open scoped Classical in
theorem joint_iff {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (E : Label → (↥P → Bit) → Prop) (D : ℤ) (l : Label) :
    l ∈ joint P E D ↔ jointAtPrimes P E D l := by
  constructor
  · intro h N
    obtain ⟨z,he,hf⟩ := (Finset.mem_filter.mp h).2
    have pu : ∀ p ∈ P ∪ oddPlaces D, Nat.Prime p ∧ p ≠ 2 := by
      intro p h
      exact (Finset.mem_union.mp h).elim (hp p) (odd_info D p)
    obtain ⟨q,hle,hq,ho,hn,hr,hz⟩ := realize _ pu l z N
    have h₁ : (fun i : ↥P => symbol (signed l q) i.val) = (fun i => z i.val) :=
      funext fun i => hz _ (Finset.mem_union_left _ i.property)
    have h₂ : assignment (oldPrime D) l q = (fun i => z i.val) :=
      funext fun i => hz _ (Finset.mem_union_right _ i.property)
    refine ⟨q,hle,hq,ho,hn,hr,by rwa [h₁],?_⟩
    rw [actual_iff D l q hq ho (fun h => hn (Finset.mem_union_right _ h)) hr,h₂]
    exact hf
  · intro h
    obtain ⟨q,_,hq,ho,hn,hr,he,ha⟩ := h 0
    rw [actual_iff D l q hq ho (fun h => hn (Finset.mem_union_right _ h)) hr] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p => symbol (signed l q) p,he,ha⟩

open scoped Classical in
theorem disjoint_primes {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (E : Label → (↥P → Bit) → Prop) {D : ℤ} (hs : Squarefree D)
    (hd : Disjoint P (oddPlaces D)) (hm : 5 ≤ (Finset.univ.filter fun l => ∃ z, E l z).card) :
    2 ≤ (Finset.univ.filter (jointAtPrimes P E D)).card := by
  have h : Finset.univ.filter (jointAtPrimes P E D) = joint P E D := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ,true_and,joint_iff hp]
  rw [h]
  exact disjoint_common E hs hd hm

theorem labels_iff (D : ℤ) (l : Label) :
    l ∈ labels D ↔ ∀ N : ℕ, ∃ q > N, Nat.Prime q ∧ q ≠ 2 ∧ q ∉ oddPlaces D ∧
      q % 8 = qResidue l ∧ actual D l q := by
  rw [labels,mem_possible]
  constructor
  · rintro ⟨z,hz⟩ N
    let z' : ℕ → Bit := fun i => if h : i ∈ oddPlaces D then z ⟨i,h⟩ else 0
    obtain ⟨q,hle,hq,ho,hn,hr,he⟩ := realize _ (odd_info D) l z' N
    have hf : assignment (oldPrime D) l q = z := by
      ext i
      simpa [z',i.property,assignment,oldPrime] using he i.val i.property
    exact ⟨q,hle,hq,ho,hn,hr,(actual_iff D l q hq ho hn hr).mpr (hf.symm ▸ hz)⟩
  · intro h
    obtain ⟨q,_,hq,ho,hn,hr,ha⟩ := h 0
    exact ⟨_,(actual_iff D l q hq ho hn hr).mp ha⟩

end TwistCompatibility.Elliptic.Redei
