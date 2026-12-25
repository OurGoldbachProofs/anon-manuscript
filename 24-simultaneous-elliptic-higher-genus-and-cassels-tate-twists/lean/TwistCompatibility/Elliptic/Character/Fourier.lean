import TwistCompatibility.Elliptic.Character.Mask
import TwistCompatibility.Elliptic.Character.Stationary

noncomputable section
namespace TwistCompatibility.Elliptic.Phase.System
open Matrix Finset
open scoped Classical

variable {ι ο K : Type} [Fintype ι] [Fintype ο] [Field K] [Fintype K] (D : System ι ο K)

/-- The character sum for a feasible frequency of bordered rank r is bounded by this term. -/
def allowance (r : ℕ) (t : ι → K) : ℤ :=
  if D.stratum r t then
    2 ^ Fintype.card ι * (Fintype.card K : ℤ)^(2*(Fintype.card ι + Fintype.card ο)-r)
  else 0

theorem allowance_nonneg (r : ℕ) (t : ι → K) : 0 ≤ D.allowance r t := by
  unfold allowance
  split <;> positivity

theorem sum_allowance :
    (∑ t, ∑ r : Fin (Fintype.card ι + Fintype.card ο + 1), D.allowance r.val t) =
      ∑ r : Fin (Fintype.card ι + Fintype.card ο + 1),
        (Nat.card {t // D.stratum r.val t} : ℤ) *
          (2^Fintype.card ι * (Fintype.card K : ℤ) ^
            (2*(Fintype.card ι + Fintype.card ο)-r.val)) := by
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [allowance, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, sum_mul]
  simp

variable [CharP K 2]

theorem frequency_bound (t : ι → K) :
    (Fintype.card K : ℤ) ^ (2 * Fintype.card ο) * D.contribution t ≤
      ∑ r : Fin (Fintype.card ι + Fintype.card ο + 1), D.allowance r.val t := by
  by_cases h : D.contribution t = 0
  · rw [h,mul_zero]
    exact sum_nonneg fun _ _ => D.allowance_nonneg _ _
  have hm := (D.border t).rank_le_card_width
  rw [Fintype.card_sum] at hm
  let r : Fin (Fintype.card ι + Fintype.card ο + 1) := ⟨(D.border t).rank, Nat.lt_succ_of_le hm⟩
  have he : D.stratum r.val t := ⟨D.nonzero_feasible t h, rfl⟩
  apply le_trans _ (single_le_sum (f := fun j => D.allowance j.val t)
    (fun j _ => D.allowance_nonneg _ _) (mem_univ r))
  rw [allowance, ite_eq_left he]
  exact D.scaled_bound t

/-- Affine output constraints of arbitrary cardinality, with no nonemptiness
or positive-rank hypotheses on either index set. -/
theorem fourier :
    Nat.card {z // D.good z} * Fintype.card K ^ (Fintype.card ι + 2 * Fintype.card ο) ≤
      ∑ r : Fin (Fintype.card ι + Fintype.card ο + 1), Nat.card {t // D.stratum r.val t} *
        (2^Fintype.card ι * Fintype.card K ^ (2*(Fintype.card ι + Fintype.card ο)-r.val)) := by
  have h := sum_le_sum (s := univ) fun t _ => D.frequency_bound t
  rw [← mul_sum, ← D.expansion, mul_comm, mul_assoc, ← pow_add, D.sum_allowance] at h
  exact_mod_cast h

end TwistCompatibility.Elliptic.Phase.System
