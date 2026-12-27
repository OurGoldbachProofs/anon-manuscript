module

public import SymmetricTableauxAndCodingBounds.SymTrudi

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace SymmetricTableauxAndCodingBounds.Lattice


open Finset

variable {k : ℕ} {lam : Fin k → ℕ} {i t : Fin k} {j : ℕ}

/-- The arm includes its origin, the leg is strictly below the origin. -/
def hook (lam : Fin k → ℕ) (i : Fin k) (j : ℕ) : ℕ :=
  lam i - j + #(univ.filter (fun t : Fin k => i < t ∧ j < lam t))

lemma hook_mem (hj : j < lam i) : hook lam i j ∈ Icc 1 (target lam i) := by
  have h := card_le_card (show (univ.filter fun t : Fin k => i < t ∧ j < lam t) ⊆ Ioi i from
    fun _ ht => mem_Ioi.mpr (mem_filter.mp ht).2.1)
  rw [Fin.card_Ioi] at h
  rw [mem_Icc,hook,target,offset]
  omega

lemma hook_strict (lam : Fin k → ℕ) (i : Fin k) :
    StrictAntiOn (hook lam i) (range (lam i)) := by
  intro x hx y hy hxy
  have h := card_le_card (show (univ.filter fun t : Fin k => i < t ∧ y < lam t) ⊆
      (univ.filter fun t : Fin k => i < t ∧ x < lam t) from fun t ht =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2.1,hxy.trans (mem_filter.mp ht).2.2⟩)
  have := mem_range.mp hy
  unfold hook
  omega

lemma hook_ne_gap (hl : Antitone lam) (ht : i < t) (hj : j < lam i) :
    hook lam i j ≠ target lam i - target lam t := by
  unfold hook target offset
  by_cases h : j < lam t
  · have sub : Ioc i t ⊆ (univ.filter fun u : Fin k => i < u ∧ j < lam u) := by
      intro u hu
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hu
      exact mem_filter.mpr ⟨mem_univ _,h₁,h.trans_le (hl h₂)⟩
    have hc := card_le_card sub
    rw [Fin.card_Ioc] at hc
    omega
  · have sub : (univ.filter fun u : Fin k => i < u ∧ j < lam u) ⊆ Ioo i t := by
      intro u hu
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
      exact mem_Ioo.mpr ⟨h₁,lt_of_not_ge fun htu => h (h₂.trans_le (hl htu))⟩
    have hc := card_le_card sub
    rw [Fin.card_Ioo] at hc
    omega

lemma gap_injective (hl : Antitone lam) (i : Fin k) :
    Set.InjOn (fun t => target lam i - target lam t) (Ioi i) := by
  intro t ht u hu h
  have ha := target_anti hl (mem_Ioi.mp ht)
  have hb := target_anti hl (mem_Ioi.mp hu)
  apply (target_anti hl).injective
  dsimp only at h
  omega

lemma row_disjoint (hl : Antitone lam) (i : Fin k) :
    Disjoint ((range (lam i)).image (hook lam i))
      ((Ioi i).image fun t => target lam i - target lam t) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,h⟩ := mem_image.mp hy
  exact hook_ne_gap hl (mem_Ioi.mp ht) (mem_range.mp hj) h.symm

theorem row_values (hl : Antitone lam) (i : Fin k) :
    (range (lam i)).image (hook lam i) ∪
      (Ioi i).image (fun t => target lam i - target lam t) = Icc 1 (target lam i) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact hook_mem (mem_range.mp hj)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      have := target_anti hl (mem_Ioi.mp ht)
      rw [mem_Icc]; omega
  · rw [card_union_of_disjoint (row_disjoint hl i),
      card_image_iff.mpr (hook_strict lam i).injOn,
      card_image_iff.mpr (gap_injective hl i),card_range,Fin.card_Ioi,
      Nat.card_Icc,target,offset]
    omega

lemma row_product (hl : Antitone lam) (i : Fin k) :
    (∏ j ∈ range (lam i), hook lam i j) *
      (∏ t ∈ Ioi i, (target lam i - target lam t)) = (target lam i).factorial := by
  have h := congrArg (fun s : Finset ℕ => ∏ x ∈ s, x) (row_values hl i)
  rw [prod_union (row_disjoint hl i),prod_image (hook_strict lam i).injOn,
    prod_image (gap_injective hl i),← Ico_add_one_right_eq_Icc,prod_Ico_eq_prod_range] at h
  simpa only [Nat.add_sub_cancel, Nat.add_comm 1, prod_range_add_one_eq_factorial] using h

theorem hook_product (hl : Antitone lam) :
    (∏ i, ∏ j ∈ range (lam i), (hook lam i j : ℚ)) *
      (∏ i, ∏ t ∈ univ.filter (i < ·), ((target lam i : ℚ) - target lam t)) =
    ∏ i, ((target lam i).factorial : ℚ) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← row_product hl i,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]
  rw [show univ.filter (i < ·) = Ioi i by ext; simp]
  congr 1
  exact prod_congr rfl fun t ht => (Nat.cast_sub (target_anti hl (mem_Ioi.mp ht)).le).symm

lemma content_row (lam : Fin k → ℕ) (i : Fin k) :
    (∏ j ∈ range (lam i), (k+j-i.val)) * (offset i).factorial =
    (target lam i).factorial := by
  rw [mul_comm,target,Nat.factorial_eq_prod_range_add_one,
    Nat.factorial_eq_prod_range_add_one,prod_range_add]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  unfold offset
  omega

theorem content_product (lam : Fin k → ℕ) :
    (∏ i, ∏ j ∈ range (lam i), ((k + j - i.val : ℕ) : ℚ)) *
      (∏ i : Fin k, (i.val.factorial : ℚ)) =
    ∏ i, ((target lam i).factorial : ℚ) := by
  have h : (∏ i : Fin k, ((offset i).factorial : ℚ)) = ∏ i : Fin k, (i.val.factorial : ℚ) :=
    Equiv.prod_comp Fin.revPerm fun i => (i.val.factorial : ℚ)
  rw [← h,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [← content_row lam i,Nat.cast_mul,Nat.cast_prod]

end SymmetricTableauxAndCodingBounds.Lattice
