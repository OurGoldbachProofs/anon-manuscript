module

public import CharTwoPadicLittlewoodNumberWalls.PlwCore
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace Plw

variable {K : Type*} [Field K]

variable {S : ℕ → K} {d w : ℕ}

theorem hankel_zero {n : ℕ} :
    (Hankel S n).det = 0 ↔
      ∃ q : Fin n → K, q ≠ 0 ∧ ∀ i < n, coeff S q i = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, fun i hi => congrFun h ⟨i, hi⟩⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, funext fun i => h _ i.isLt⟩

theorem coeff_comm {n m : ℕ} (x : Fin n → K) (y : Fin m → K) (r : ℕ) :
    ∑ j, coeff S x (r+j.val) * y j = ∑ i, coeff S y (r+i.val) * x i := by
  simp only [coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [add_right_comm r, mul_right_comm]

theorem last_support {n : ℕ} (hd : d ≤ n) (h : (Hankel S d).det ≠ 0)
    {y : Fin n → K} (hy : y ≠ 0) (hz : ∀ i < n, coeff S y i = 0) :
    ∃ a : Fin n, d ≤ a.val ∧ y a ≠ 0 ∧ ∀ j : Fin n, a.val < j.val → y j = 0 := by
  classical
  have he : (Finset.univ.filter fun j => y j ≠ 0).Nonempty := by
    by_contra hn
    apply hy
    funext j
    by_contra hj
    exact hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image _ Fin.val he
  have hya := (Finset.mem_filter.mp ha).2
  have ht : ∀ j : Fin n, a.val < j.val → y j = 0 := by
    intro j hj
    by_contra hne
    exact (Nat.not_le.mpr hj) (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  refine ⟨a, ?_, hya, ht⟩
  by_contra! hlt
  let f : Fin d → Fin n := fun i => i.castLE hd
  apply h
  rw [hankel_zero]
  refine ⟨fun i => y (f i), ?_, fun i hi => ?_⟩
  · exact fun heq => hya (congrFun heq ⟨a.val, hlt⟩)
  · rw [← hz i (by omega)]
    unfold coeff
    have hi' : Function.Injective f := fun u v huv => Fin.ext (congrArg (@Fin.val n) huv)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
      (f := fun j => S (i+j.val) * y j) (by
        intro j _ hj
        have hja : a.val < j.val := by
          by_contra! hle
          exact hj (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        rw [ht _ hja, mul_zero])]
    rw [Finset.sum_image hi'.injOn]
    rfl

/-- Two annihilators paired against each other force the next discrepancy. -/
theorem extend_zero (h : (Hankel S d).det ≠ 0) {a : ℕ}
    (hs : (Hankel S (d+a+1)).det = 0)
    {x : Fin (d+1) → K} (hx : ∀ i < d+a, coeff S x i = 0) :
    coeff S x (d+a) = 0 := by
  obtain ⟨y, hy, hz⟩ := hankel_zero.mp hs
  obtain ⟨j, hj, hn, ht⟩ := last_support (by omega) h hy hz
  let r := d+a-j.val
  have hr : r + j.val = d+a := by unfold r; omega
  have he := coeff_comm (S := S) x y r
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro k _ hk
    by_cases hl : k.val < j.val
    · rw [hx _ (by omega), zero_mul]
    · rw [ht k (by omega), mul_zero]), hr] at he
  have hh : ∑ i, coeff S y (r+i.val) * x i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hz _ (by omega), zero_mul]
  exact (mul_eq_zero.mp (he.trans hh)).resolve_right hn

theorem gap_to_bad (hw : 0 < w) (hg : Gap S d w) :
    ∃ e ≤ d, Bad S e w := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : (Hankel S d).det = 0
    · cases d with
      | zero => simp [Hankel] at hd
      | succ k =>
        have hg' : Gap S k w := by
          intro a ha
          cases a with
          | zero => exact hd
          | succ b => rw [show k + b.succ + 1 = k.succ + b + 1 by omega]; exact hg b (by omega)
        obtain ⟨e, he, hb⟩ := ih k (by omega) hg'
        exact ⟨e, by omega, hb⟩
    · obtain ⟨x, hx, hz⟩ := hankel_zero.mp (hg 0 hw)
      refine ⟨d, le_rfl, x, hx, ?_⟩
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        by_cases hle : i < d+1
        · exact hz i hle
        · have he : i = d+(i-d) := by omega
          exact (congrArg (coeff S x) he).trans
            (extend_zero hd (hg (i-d) (by omega)) (x := x)
              fun b hb => ih b (by omega) (by omega))

end Plw
