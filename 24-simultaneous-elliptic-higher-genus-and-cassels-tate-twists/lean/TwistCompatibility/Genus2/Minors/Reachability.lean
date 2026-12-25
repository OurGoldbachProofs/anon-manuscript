import TwistCompatibility.Genus2.Minors.Parity

noncomputable section
namespace TwistCompatibility.Genus2.Minors
open Matrix
variable {ι κ K : Type} [Field K] [CharP K 2] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {r : κ → ℕ}

/-- The common quadratic refinement is expressed by a zero diagonal in the
projected coordinates. A symmetric background alone does not ensure parity. -/
theorem reach_one (c : ℕ) (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (hd : ∀ j, A j j = 0)
    (P : ∀ i, Matrix (Fin (r i)) ι K) :
    (∃ I, c + nullity (border A P I) = 1) ↔
      (c + Fintype.card ι - (universal A P).rank = 1 ∨
        (c + Fintype.card ι - (universal A P).rank = 0 ∧ ∃ i, r i = 1)) := by
  obtain ⟨⟨I,hI⟩,hl⟩ := branch_minimum c hr A ha P
  change c + nullity (border A P I) = _ at hI
  constructor
  · rintro ⟨J,hJ⟩
    have hb : c + Fintype.card ι - (universal A P).rank ≤ c + nullity (border A P J) :=
      hl (Set.mem_range_self J)
    by_cases h : ∃ i, r i = 1
    · exact or_iff_not_imp_left.mpr fun h₁ => ⟨by omega,h⟩
    have ht : ∀ i, r i = 2 := fun i => (hr i).resolve_left (fun e => h ⟨i,e⟩)
    left
    have hi := border_parity A ha hd P I
    have hj := border_parity A ha hd P J
    have hp := all_pairs ht I
    have hq := all_pairs ht J
    omega
  · rintro (h|⟨h,i,hi⟩)
    · exact ⟨I,hI.trans h⟩
    have hc : c = 0 := by omega
    have hz : nullity (border A P I) = 0 := by omega
    by_cases he : i ∈ I
    · refine ⟨I.erase i, ?_⟩
      rw [hc, zero_add]
      apply (toggle_one A ha hd P (Finset.notMem_erase i I) hi).2
      rwa [Finset.insert_erase he]
    · exact ⟨insert i I, by rw [hc,zero_add]; exact (toggle_one A ha hd P he hi).1 hz⟩

theorem reach_zero (c : ℕ) (hr : ∀ i, r i = 1 ∨ r i = 2)
    (A : Matrix ι ι K) (ha : Aᵀ = A) (P : ∀ i, Matrix (Fin (r i)) ι K) :
    (∃ I, c + nullity (border A P I) = 0) ↔
      c + Fintype.card ι - (universal A P).rank = 0 := by
  obtain ⟨⟨I,hI⟩,hl⟩ := branch_minimum c hr A ha P
  change c + nullity (border A P I) = _ at hI
  constructor
  · rintro ⟨J,hJ⟩
    exact Nat.eq_zero_of_le_zero ((hl (Set.mem_range_self J)).trans hJ.le)
  · exact fun h => ⟨I,hI.trans h⟩

structure Branch (K : Type) [Field K] where
  dim : ℕ
  sites : ℕ
  c : ℕ
  r : Fin sites → ℕ
  hr : ∀ i, r i = 1 ∨ r i = 2
  A : Matrix (Fin dim) (Fin dim) K
  ha : Aᵀ = A
  hd : ∀ j, A j j = 0
  P : ∀ i, Matrix (Fin (r i)) (Fin dim) K

namespace Branch
def μ (D : Branch K) := D.c + D.dim - (universal D.A D.P).rank

def value (D : Branch K) (I : Finset (Fin D.sites)) := D.c + nullity (border D.A D.P I)

theorem zero_iff {β : Type} (D : β → Branch K) :
    (∃ b I, (D b).value I = 0) ↔ ∃ b, (D b).μ = 0 := by
  apply exists_congr
  intro b
  simpa only [value, μ, Fintype.card_fin] using
    reach_zero (D b).c (D b).hr (D b).A (D b).ha (D b).P

theorem one_iff {β : Type} (D : β → Branch K) :
    (∃ b I, (D b).value I = 1) ↔
      (∃ b, (D b).μ = 1) ∨ (∃ b, (D b).μ = 0 ∧ ∃ i, (D b).r i = 1) := by
  rw [← exists_or]
  apply exists_congr
  intro b
  simpa only [value, μ, Fintype.card_fin] using
    reach_one (D b).c (D b).hr (D b).A (D b).ha (D b).hd (D b).P

end Branch
end TwistCompatibility.Genus2.Minors
