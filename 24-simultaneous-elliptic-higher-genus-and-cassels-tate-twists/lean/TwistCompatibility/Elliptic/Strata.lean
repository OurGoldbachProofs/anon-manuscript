import TwistCompatibility.Elliptic.Fibers.Frequency

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open scoped Classical
open Matrix
variable {ι ο K : Type} [Fintype ι] [Fintype ο] [Field K] [Fintype K] [CharP K 2]
    (D : System ι ο K)

/-- Uniform in the two output ranks and in every restriction of a given support. -/
def uniformCost (k : ℕ) := (k+2+1) * (cost k 2 * 2^k)

theorem term_bound (r : Fin (Fintype.card ι + Fintype.card ο + 1)) :
    Nat.card {t // D.stratum r.val t} * (2^Fintype.card ι *
        Fintype.card K ^ (2*(Fintype.card ι + Fintype.card ο)-r.val)) ≤
    cost (Fintype.card ι) (Fintype.card ο) * 2^Fintype.card ι *
        Fintype.card K ^ (2*Fintype.card ι + Fintype.card ο) := by
  by_cases h : Fintype.card ο ≤ r.val
  · refine (Nat.mul_le_mul_right _ (D.frequency _ h)).trans (le_of_eq ?_)
    have e : r.val - Fintype.card ο + (2*(Fintype.card ι + Fintype.card ο)-r.val) =
        2*Fintype.card ι + Fintype.card ο := by omega
    rw [← e,pow_add]
    ring
  have empty : IsEmpty {t // D.stratum r.val t} := by
    constructor
    rintro ⟨t,ht⟩
    obtain ⟨I,hi,_⟩ := D.choose_chart t
    rw [ht.2] at hi
    omega
  simp

theorem sum_bound {k : ℕ} (hn : Fintype.card ι ≤ k) (ho : Fintype.card ο ≤ 2) :
    (∑ r : Fin (Fintype.card ι + Fintype.card ο + 1),
      Nat.card {t // D.stratum r.val t} * (2^Fintype.card ι *
        Fintype.card K ^ (2*(Fintype.card ι + Fintype.card ο)-r.val))) ≤
      uniformCost k * Fintype.card K ^ (2*Fintype.card ι + Fintype.card ο) := by
  have le : cost (Fintype.card ι) (Fintype.card ο) ≤ cost k 2 := by
    unfold cost chartCost
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hn)
    exact (Nat.pow_le_pow_left (show 2 * (Fintype.card ι + Fintype.card ο) + 2 ≤
      2*(k+2)+2 by omega) _).trans (Nat.pow_le_pow_right (by omega) hn)
  refine (Finset.sum_le_sum fun r _ => D.term_bound r).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
    (Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) hn)))

end TwistCompatibility.Elliptic.Phase.System
