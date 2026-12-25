import AlgebraicLifting.CharTwo.Count

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.CharTwo.Directed
open Matrix Finset AlgebraicLifting.CharTwo.Frequency
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2] [Fintype K]
namespace Model
variable (A : Model ι K)


def DAG {ι K : Type} [Zero K] (W : Matrix ι ι K) (e : ι → K) :=
  ∀ B : Finset ι, (∀ i ∈ B, e i = 0) → B.Nonempty →
    ∃ j ∈ B, ∀ l ∈ B, W l j = 0

theorem sumStep (B : Finset ι) (j : ι) (hj : j ∈ B) (f : Vec ι K →+ K)
    (T : Finset (ι → K)) (R : ℤ)
    (h : ∀ g, ∑ t ∈ T, |A.total (B.erase j) g t| ≤ R) :
    ∑ t ∈ T, |A.total B f t| ≤ 2*R := by
  let q : ℤ := Fintype.card K
  apply le_of_mul_le_mul_right _ (show 0 < q^2 by unfold q; positivity)
  rw [sum_mul]
  calc
    _ ≤ ∑ t ∈ T, (|A.total (B.erase j) f t| * q^2 +
        ∑ a, |A.total (B.erase j) (A.twist f j a) t|) := by
      refine sum_le_sum fun t _ => ?_
      rw [← abs_of_nonneg (show 0 ≤ q^2 by positivity), ← abs_mul, ← abs_mul, A.expand B j hj]
      exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ R * q^2 + ∑ _a : V K, R := by
      rw [sum_add_distrib, ← sum_mul, sum_comm (s := T)]
      exact add_le_add (mul_le_mul_of_nonneg_right (h f) (sq_nonneg _))
        (sum_le_sum fun a _ => h _)
    _ = _ := by
      simp [V,q]
      ring

theorem peeling (ha : DAG A.W A.e) (B : Finset ι) (low : ∀ i ∈ B, A.e i = 0)
    (f : Vec ι K →+ K) (T : Finset (ι → K)) (h : A.run B T) :
    ∑ t ∈ T, |A.total B f t| ≤
      2^B.card * (sizeBound (Fintype.card ι) (Fintype.card K) : ℤ) := by
  induction B using Finset.strongInductionOn generalizing T f with
  | _ B ih =>
    rcases eq_empty_or_nonempty B with rfl|hne
    · simpa only [card_empty,pow_zero,one_mul] using A.last T h f
    obtain ⟨j,hj,hw⟩ := ha B low hne
    let S := T.filter (fun t => A.total B f t ≠ 0)
    have ht (g : Vec ι K →+ K) := ih (B.erase j) (erase_ssubset hj)
      (fun i hi => low _ (mem_of_mem_erase hi)) g S (A.step B low j hj hw f T h)
    have he : ∑ t ∈ S, |A.total B f t| = ∑ t ∈ T, |A.total B f t| := by
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      split <;> simp_all only [ne_eq,not_not,abs_zero]
    rw [← he, show B.card = (B.erase j).card+1 by rw [card_erase_add_one hj],pow_succ',
        mul_assoc]
    exact A.sumStep B j hj f S _ ht

def allowed (z : Vec ι K) := A.Q z = 0 ∧ ∀ i, A.e i = 0 → A.u i z ≠ 0

def scale (n : ℕ) := 2^n * (2^n * cost n)

theorem count (ha : DAG A.W A.e) :
    Nat.card {z // A.allowed z} ≤ scale (Fintype.card ι) * Fintype.card K ^ Fintype.card ι := by
  let B := univ.filter fun i => A.e i = 0
  have he : (Nat.card {z // A.allowed z} : ℤ) *
      (Fintype.card K : ℤ)^Fintype.card ι = ∑ t, A.total B 0 t := by
    unfold total
    rw [sum_comm, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← sum_boole, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    simp only [AddMonoidHom.zero_apply, add_zero, ← mul_sum,orth,mask,B,mem_filter,mem_univ,
      true_and,allowed]
    by_cases hz : A.Q z = 0 <;> by_cases hh : ∀ i, A.e i = 0 → A.u i z ≠ 0 <;> simp [hz,hh]
  have hrun : A.run B univ := by
    intro t _
    refine ⟨∅,by simp,by simp,?_⟩
    intro s _ hv _ i hi
    exact hv i (by simpa [B] using hi)
  have hl (i) (hi : i ∈ B) : A.e i = 0 := (mem_filter.mp hi).2
  have h := le_trans he.le ((sum_le_sum (s := univ) (fun t _ => le_abs_self _)).trans
    (A.peeling ha B hl 0 univ hrun))
  norm_cast at h
  apply le_of_mul_le_mul_right _ (show 0 < Fintype.card K ^ Fintype.card ι by positivity)
  refine h.trans ?_
  rw [sizeBound, two_mul, pow_add, scale]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    B.card_le_univ)).trans ?_
  exact le_of_eq (by ring)

end Model
end AlgebraicLifting.CharTwo.Directed
