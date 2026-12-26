import FixedResidueHughes.ThirdShift

namespace FixedResidueHughes
open Finset Polynomial
noncomputable section

section
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- Clear the square-root denominators of a stationary equation. -/
def radicalFactor (y : ι → K) (r : K) (e : ι → K) : K :=
  r*(∏ i, y i) + ∑ i, e i * ∏ j ∈ univ.erase i, y j

theorem radicalClear (y : ι → K) (r : K) (e : ι → K) (hy : ∀ i, y i ≠ 0)
    (h : r + ∑ i, e i/y i = 0) : radicalFactor y r e = 0 := by
  have hu (i : ι) : e i * ∏ j ∈ univ.erase i, y j =
      (e i/y i)*(∏ j, y j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_assoc, div_mul_cancel₀ _ (hy i)]
  unfold radicalFactor
  simp_rw [hu]
  rw [← sum_mul, ← add_mul,h,zero_mul]

theorem radicalPole (y : ι → K) (r : K) (e : ι → K) (i : ι)
    (hi : y i = 0) (hu : ∀ j, j ≠ i → y j ≠ 0) (he : e i ≠ 0) :
    radicalFactor y r e ≠ 0 := by
  unfold radicalFactor
  rw [prod_eq_zero (mem_univ i) hi,mul_zero,zero_add,sum_eq_single_of_mem i (mem_univ i)]
  · apply mul_ne_zero he
    exact prod_ne_zero_iff.mpr (fun j hj => hu j (mem_erase.mp hj).1)
  intro j _ hj
  rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩) hi,mul_zero]

theorem normAtPole (y : ι → K) (r : K) (a : ι → K) (i : ι)
    (hi : y i = 0) (hu : ∀ j, j ≠ i → y j ≠ 0) (ha : a i ≠ 0) :
    (∏ s : ι → Bool, radicalFactor (fun j => if s j then -y j else y j) r a) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro s _
  apply radicalPole _ _ _ i _ _ ha
  · simp [hi]
  intro j hj
  split <;> simp [hu j hj]

theorem finiteStationaryCount (p : K[X]) (T : Finset K) (x : K) (n : ℕ)
    (h : p.eval x ≠ 0) (hd : p.natDegree ≤ n*2^n)
    (ht : ∀ t ∈ T, p.eval t=0) : T.card ≤ n*2^n := by
  have hp : p ≠ 0 := fun he => h (by rw [he,eval_zero])
  refine le_trans ?_ ((card_roots' p).trans hd)
  apply Multiset.card_le_card
  apply Finset.val_le_iff_val_subset.mpr
  intro t h'
  exact (mem_roots hp).mpr (ht t h')
end

/-- Group a smooth divisor by prime band before cutting a convolution. -/
theorem crossingBand (m z l : ℚ) (k : ℕ)
    (h₀ : m < l) (h₁ : l ≤ m+k*z) :
    ∃ i : ℕ, i < k ∧ m+i*z < l ∧ l ≤ m+(i+1:ℕ)*z ∧ m+(i+1:ℕ)*z < l+z := by
  induction k with
  | zero => simp at h₁; exact (not_le.mpr h₀ h₁).elim
  | succ k ih =>
    rcases lt_or_ge (m+(k:ℚ)*z) l with h|h
    · refine ⟨k, Nat.lt_succ_self k,h,h₁,?_⟩
      push_cast
      linarith
    obtain ⟨i,hi,hi'⟩ := ih h
    exact ⟨i, by omega, hi'⟩

theorem cutWeight {K : Type} [CommSemiring K] (s : Finset K) (n k : ℕ) (h : k ≤ n) :
    (∑ x ∈ s, x)^n=(∑ x ∈ s, x)^k*(∑ x ∈ s, x)^(n-k) := by
  rw [← pow_add,Nat.add_sub_of_le h]

theorem positivePrimePart (prime model total loss err : ℚ)
    (hm : 0 < model) (he : err ≤ model/500)
    (hl : loss ≤ 987/1000*model) (ht : total ≥ model-loss-err)
    (hp : total ≤ prime) : model/100 < prime := by linarith

theorem boxLower (a b c r d A B C D N : ℚ) (ha : A ≤ a) (ha' : a ≤ A+1)
    (hb : B ≤ b) (hb' : b ≤ B+1) (hc : C ≤ c) (hc' : c ≤ C+1)
    (hd : D ≤ d) (hd' : d ≤ D+1) (hr : r=N-a-b-c) :
    let R := N-A-B-C
    R-3 ≤ r ∧ R+B+D-2 ≤ r+b+d ∧ r+b+d ≤ R+B+D+1 ∧
    R+C+D-2 ≤ r+c+d ∧ r+c+d ≤ R+C+D+1 ∧
    R+D-3 ≤ r+d ∧ r+d ≤ R+D+1 ∧ A-D-1 ≤ a-d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end
end FixedResidueHughes
