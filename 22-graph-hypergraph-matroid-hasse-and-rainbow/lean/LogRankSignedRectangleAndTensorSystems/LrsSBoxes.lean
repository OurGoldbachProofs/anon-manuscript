import LogRankSignedRectangleAndTensorSystems.LrsSTensor
import LogRankSignedRectangleAndTensorSystems.LrsSHls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace LogRankSignedRectangleAndTensorSystems

variable {X Y I : Type} {P : Set X → Prop} {f : X → ℝ} {n : ℕ}

-- The predicate P specifies which subsets of X are boxes for its
-- coordinate structure. A further axis appends a free subset of Y.
def BoxSum (P : Set X → Prop) (f : X → ℝ) (n : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ n ∧ ∃ a : Fin m → Set X, ∃ s : Fin m → ℝ,
    (∀ i, P (a i)) ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ x, f x = ∑ i, s i * bit (a i) x

def appendBox (P : Set X → Prop) (Y : Type) (b : Set (X × Y)) : Prop :=
  ∃ a : Set X, ∃ t : Set Y, P a ∧ b = a ×ˢ t

theorem box_family [Fintype I] (a : I → Set X) (s : I → ℝ) (h : Fintype.card I ≤ n)
    (hp : ∀ i, P (a i)) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (e : ∀ x, f x = ∑ i, s i * bit (a i) x) : BoxSum P f n := by
  let u := (Fintype.equivFin I).symm
  exact ⟨_,h,a ∘ u,s ∘ u,fun i => hp (u i),fun i => hs (u i),
    fun x => (e x).trans (Fintype.sum_equiv u _ _ (fun _ => rfl)).symm⟩

theorem box_summation [Fintype I] (g : I → X → ℝ) (h : ∀ i, BoxSum P (g i) n) :
    BoxSum P (fun x => ∑ i, g i x) (Fintype.card I * n) := by
  choose m hm a s hp hs e using h
  apply box_family (I := Σ i, Fin (m i)) (fun i => a i.1 i.2) (fun i => s i.1 i.2)
  · simp only [Fintype.card_sigma, Fintype.card_fin]
    simpa using Finset.sum_le_card_nsmul Finset.univ m n (fun i _ => hm i)
  · exact fun i => hp i.1 i.2
  · exact fun i => hs i.1 i.2
  · intro x
    rw [Fintype.sum_sigma]
    exact Fintype.sum_congr _ _ (fun i => e i x)

theorem box_difference (h : BoxSum P f n) (a b : Set Y) :
    BoxSum (appendBox P Y)
      (fun z => f z.1 * bit a z.2 - f z.1 * bit b z.2) (2 * n) := by
  obtain ⟨m,hm,c,s,hc,hs,e⟩ := h
  apply box_family (I := Fin m ⊕ Fin m)
    (Sum.elim (fun i => c i ×ˢ a) (fun i => c i ×ˢ b))
    (Sum.elim s (fun i => -s i))
  · simpa [two_mul] using Nat.add_le_add hm hm
  · rintro (i|i)
    · exact ⟨c i,a,hc i,rfl⟩
    · exact ⟨c i,b,hc i,rfl⟩
  · rintro (i|i)
    · exact hs i
    · change -s i = 1 ∨ -s i = -1
      rcases hs i with hi|hi <;> simp [hi]
  · rintro ⟨x,y⟩
    rw [Fintype.sum_sum_type]
    simp only [e, Sum.elim_inl, Sum.elim_inr, bit_prod_set, Finset.sum_mul, mul_assoc,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem box_slice_lift [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {r : ℕ}
    (hb : Binary M) (hr : M.rank ≤ r) (hs : ∀ i, BoxSum P (M.col i) n) :
    BoxSum (appendBox P Y) (fun z => M z.1 z.2) (hlsCost r * n) := by
  obtain ⟨S,hi,hd⟩ := exists_distinct_spanning M
  choose A B hA hB e using hd
  let g := fun (i : ↥S) (z : X × Y) =>
    M z.1 i.val * bit {y | i.val ∈ A y} z.2 - M z.1 i.val * bit {y | i.val ∈ B y} z.2
  have hg (i : ↥S) : BoxSum (appendBox P Y) (g i) (2 * n) :=
    box_difference (hs i.val) {y | i.val ∈ A y} {y | i.val ∈ B y}
  have eq : (fun z : X × Y => M z.1 z.2) = fun z => ∑ i, g i z := by
    funext z
    unfold g
    rw [Finset.sum_sub_distrib, slice_sum M A hA, slice_sum M B hB]
    exact e z.2 z.1
  have hc : Fintype.card ↥S * (2 * n) ≤ hlsCost r * n := by
    rw [Fintype.card_coe, ← mul_assoc, Nat.mul_comm S.card]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_left 2 (distinct_size hb hi)).trans (hlsCost_mono hr)
  obtain ⟨m,hm,h⟩ := box_summation g hg
  rw [eq]
  exact ⟨m,hm.trans hc,h⟩

end LogRankSignedRectangleAndTensorSystems
