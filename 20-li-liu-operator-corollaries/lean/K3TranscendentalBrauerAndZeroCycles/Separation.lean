import K3TranscendentalBrauerAndZeroCycles.Examples
import K3TranscendentalBrauerAndZeroCycles.QuinticPoints
import K3TranscendentalBrauerAndZeroCycles.QuinticSmooth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace K3TranscendentalBrauerAndZeroCycles

namespace Family

variable {ℓ : ℕ} [Fact ℓ.Prime] (D : Data ℓ) (L : List ℕ)

theorem sharp_index : index (size D L) = if ℓ ∣ L.length then 1 else ℓ := by
  split
  next h =>
    obtain ⟨j,x,hx⟩ := rational_point D L h
    have hg : Algebra.adjoin ℚ ({x} : Set ℚ) = ⊤ :=
      Algebra.eq_top_iff.mpr fun a => (Algebra.adjoin ℚ {x}).algebraMap_mem a
    let P : Closed D L := ⟨⟨ℚ⟩,j,x,hx,hg⟩
    have hs : size D L P = 1 := Module.finrank_self ℚ
    have hi := index_dvd (size D L) P
    rw [hs] at hi
    exact Nat.eq_one_of_dvd_one hi
  next h => exact (exact_index D L h).1

theorem degree_one_iff :
    (∃ z, degree (size D L) z = 1) ↔ Soluble D L ℚ := by
  rw [← index_one_iff,sharp_index,exact_divisibility]
  split <;> simp_all [(Fact.out : ℓ.Prime).ne_one]

end Family

namespace Quintic

theorem separation_wall : F.IsHomogeneous 5 ∧
    (∀ (K : Type) [Field K] [Algebra ℚ K], ∀ v : Fin 3 → K, v ≠ 0 →
      ∃ i, MvPolynomial.aeval v (MvPolynomial.pderiv i F) ≠ 0) ∧
    ¬Point ℚ ∧ index size = 1 ∧
    ∃ P Q : Closed, size P = 3 ∧ size Q = 2 ∧
      degree size (Finsupp.single P 1 - Finsupp.single Q 1) = 1 :=
  ⟨homogeneous,fun _ _ _ => smooth,no_rational_point,index_one,signed_cycle⟩

end Quintic

namespace UnionExample

open Certificates

/-- A finite disjoint union of two smooth projective schemes. -/
abbrev Closed := Family.Closed two [101] ⊕ Family.Closed three [101]

def size : Closed → ℕ := Sum.elim (Family.size two [101]) (Family.size three [101])

def Point (K : Type*) [Field K] : Prop :=
  Family.Soluble two [101] K ∨ Family.Soluble three [101] K

theorem cycle : ∃ P Q : Closed, size P = 3 ∧ size Q = 2 ∧
    degree size (Finsupp.single P 1 - Finsupp.single Q 1) = 1 := by
  obtain ⟨u,hu⟩ := Family.degree_prime_point three [101]
  obtain ⟨v,hv⟩ := Family.degree_prime_point two [101]
  refine ⟨.inr u,.inl v,hu,hv,?_⟩
  rw [map_sub,degree_point,degree_point]
  change (Family.size three [101] u : ℤ) - (Family.size two [101] v : ℤ) = 1
  rw [hu,hv]
  norm_num

theorem everywhere_separation :
    Point ℝ ∧ (∀ p : ℕ, ∀ [Fact p.Prime], Point ℚ_[p]) ∧ ¬Point ℚ ∧ index size = 1 := by
  refine ⟨Or.inl (Family.real_point two _),fun p _ => Or.inl (Family.padic_point two _ p),
    ?_,?_⟩
  · rw [Point,Family.exact_divisibility,Family.exact_divisibility]
    decide
  · obtain ⟨_,_,_,_,h⟩ := cycle
    exact (index_one_iff size).mpr ⟨_,h⟩

end UnionExample

end K3TranscendentalBrauerAndZeroCycles
end
