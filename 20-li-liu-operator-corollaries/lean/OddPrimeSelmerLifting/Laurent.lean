import OddPrimeSelmerLifting.Grid
import OddPrimeSelmerLifting.Duality
import Mathlib.RingTheory.LaurentSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace OddPrimeSelmerLifting

open Matrix Finset
variable {p k : ℕ} [Fact (Nat.Prime p)] {I J : Type} [Fintype I] [Fintype J]

/-- Both members of the rectangular pair descend at once, even with
arbitrary negative valuations and without taking roots of series. -/
theorem laurent_count (A : Matrix I J (ZMod p))
    (u : Fin k → I → ZMod p) (v : Fin k → J → ZMod p)
    (z : Fin k → LaurentSeries (ZMod p)) {r : ℕ}
    (h : r ≤ (pencil (A.map (algebraMap (ZMod p) (LaurentSeries (ZMod p))))
      (fun i => algebraMap _ _ ∘ u i) (fun i => algebraMap _ _ ∘ v i) z).rank) :
    (p - 1)^k ≤ #{x : Fin k → ZMod p |
      r ≤ (pencil A u v x).rank ∧ r ≤ (opposite (pencil A u v x)).rank} := by
  simp only [opposite_rank, and_self]
  simpa only [ZMod.card] using
    descent_count (algebraMap (ZMod p) (LaurentSeries (ZMod p))) A u v z h

theorem laurent_max (A : Matrix I J (ZMod p))
    (u : Fin k → I → ZMod p) (v : Fin k → J → ZMod p) :
    ∃ x : Fin k → ZMod p, ∀ z : Fin k → LaurentSeries (ZMod p),
      (pencil (A.map (algebraMap (ZMod p) (LaurentSeries (ZMod p))))
        (fun i => algebraMap _ _ ∘ u i) (fun i => algebraMap _ _ ∘ v i) z).rank ≤
      (pencil A u v x).rank := by
  obtain ⟨x, _, hx⟩ := univ.exists_max_image (fun t => (pencil A u v t).rank) univ_nonempty
  refine ⟨x, fun z => ?_⟩
  have h := laurent_count A u v z le_rfl
  have hp : 0 < (p-1)^k :=
    pow_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) k
  obtain ⟨y, hy⟩ := card_pos.mp (hp.trans_le h)
  exact (mem_filter.mp hy).2.1.trans (hx y (mem_univ _))

/-- Over the prime field the Frobenius-restricted family has the very same optimum. -/
theorem frobenius_max (A : Matrix I J (ZMod p))
    (u : Fin k → I → ZMod p) (v : Fin k → J → ZMod p) :
    ∃ x : Fin k → ZMod p, ∀ z : Fin k → LaurentSeries (ZMod p),
      (pencil (A.map (algebraMap (ZMod p) (LaurentSeries (ZMod p))))
        (fun i => algebraMap _ _ ∘ u i) (fun i => algebraMap _ _ ∘ v i)
        (fun i => z i ^ p)).rank ≤ (pencil A u v (fun i => x i ^ p)).rank := by
  obtain ⟨x, hx⟩ := laurent_max A u v
  exact ⟨x, fun z => by simpa only [ZMod.pow_card] using hx (fun i => z i ^ p)⟩

end OddPrimeSelmerLifting
