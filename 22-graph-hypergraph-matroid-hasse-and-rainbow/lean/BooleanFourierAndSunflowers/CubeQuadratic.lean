module
public import BooleanFourierAndSunflowers.CubeInfluence

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

theorem chi_mul (s t : Index n) (x : Point n) :
    chi s x * chi t x = chi (symmDiff s t) x := by
  have hu : symmDiff s t = (s ∪ t) \ (s ∩ t) := by
    ext i
    simp only [mem_symmDiff, mem_sdiff, mem_union, mem_inter]
    tauto
  have ht : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
  have he : chi ((s ∪ t) \ (s ∩ t)) x * chi (s ∩ t) x = chi (s ∪ t) x := prod_sdiff ht
  rw [hu, show chi s x * chi t x = chi (s ∪ t) x * chi (s ∩ t) x from
    prod_union_inter.symm, ← he, mul_assoc, ← sq, chi_sq, mul_one]

theorem shift_coef (f : Signal n) (s t : Index n) :
    coef (fun x => f x * chi s x) t = coef f (symmDiff s t) := by
  simp only [coef, mul_assoc, chi_mul]

theorem convolution (f g : Signal n) (s : Index n) :
    coef (fun x => f x * g x) s = ∑ t, coef f t * coef g (symmDiff s t) := by
  unfold coef
  simp only [mul_assoc]
  rw [planch]
  simp only [coef, mul_assoc, chi_mul]

def square (p : Signal n) := fun x => (p x)^2
def defect (p : Signal n) := fun x => (p x)^2 - 1

theorem low_square {p : Signal n} (hp : Low 1 p) : Low 2 (square p) := by
  intro s hs
  unfold square
  simp only [sq, convolution]
  refine sum_eq_zero fun t _ => ?_
  rcases le_or_gt t.card 1 with ht|ht
  · have hc := (card_le_card (symmDiff_subset_union (s := symmDiff s t) (t := t))).trans
      (card_union_le _ _)
    rw [symmDiff_symmDiff_cancel_right] at hc
    rw [hp (symmDiff s t) (by omega), mul_zero]
  · rw [hp _ ht, zero_mul]

theorem defect_coef (p : Signal n) {s : Index n} (hs : s ≠ ∅) :
    coef (defect p) s = coef (square p) s := by
  have h := orthogonal ∅ s
  simp only [ite_eq_right (Ne.symm hs), chi_empty, one_mul] at h
  simp only [coef, defect, square, sub_mul, one_mul, avg_sub, h, sub_zero]

theorem low_defect {p : Signal n} (hp : Low 1 p) : Low 2 (defect p) := by
  intro s hs
  rw [defect_coef p (by intro h; simp [h] at hs), low_square hp _ hs]

theorem tiny_disjoint {s t : Index n} (hs : s.card ≤ 1) (ht : t.card ≤ 1)
    (hne : s ≠ t) : Disjoint s t := by
  refine disjoint_left.mpr fun x hx hy => hne ?_
  ext y
  exact ⟨fun h => card_le_one.mp hs x hx y h ▸ hy, fun h => card_le_one.mp ht x hy y h ▸ hx⟩

theorem triple_large {s t u : Index n} (hs : s.card ≤ 1) (ht : t.card ≤ 1)
    (hu : u.card ≤ 1) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    1 < (symmDiff (symmDiff s t) u).card := by
  have hd := tiny_disjoint hs ht hst
  have hd' := disjoint_union_left.mpr ⟨tiny_disjoint hs hu hsu, tiny_disjoint ht hu htu⟩
  rw [hd.symmDiff_eq_sup]
  change 1 < (symmDiff (s ∪ t) u).card
  rw [hd'.symmDiff_eq_sup, card_union_of_disjoint hd', card_union_of_disjoint hd]
  have hpos (a b : Index n) (e : a ≠ b) : 0 < a.card + b.card := by
    by_contra! hh
    exact e ((card_eq_zero.mp (by omega : a.card = 0)).trans
      (card_eq_zero.mp (by omega : b.card = 0)).symm)
  have h₁ := hpos _ _ hst
  have h₂ := hpos _ _ hsu
  have h₃ := hpos _ _ htu
  omega


theorem square_pair {p : Signal n} (hp : Low 1 p) {s t : Index n} (hs : s.card ≤ 1)
    (ht : t.card ≤ 1) (hne : s ≠ t) :
    coef (square p) (symmDiff s t) = 2 * coef p s * coef p t := by
  unfold square
  simp only [sq, convolution]
  rw [← sum_erase_add _ _ (mem_univ s)]
  rw [sum_eq_single_of_mem t (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩)]
  · rw [symmDiff_symmDiff_cancel_right, symmDiff_comm s t, symmDiff_symmDiff_cancel_right]
    ring
  · intro u hu hu'
    rcases le_or_gt u.card 1 with h|h
    · rw [hp _ (triple_large hs ht h hne (Ne.symm (mem_erase.mp hu).1) (Ne.symm hu')),
        mul_zero]
    · rw [hp _ h, zero_mul]

theorem square_diag (p : Signal n) (s : Index n) :
    coef (square p) (symmDiff s s) = mass p := by
  rw [symmDiff_eq_empty.mpr rfl, coef_empty]
  rfl

theorem pair_term {p : Signal n} (hp : Low 1 p) (s t : Index n) :
    coef p s * (coef p t * coef (square p) (symmDiff s t)) =
      2*(coef p s)^2*(coef p t)^2 +
        if s = t then (coef p s)^2 * (mass p - 2*(coef p s)^2) else 0 := by
  split
  next h => subst t; rw [square_diag]; ring
  next h =>
    rcases le_or_gt s.card 1 with hs|hs
    · rcases le_or_gt t.card 1 with ht|ht
      · rw [square_pair hp hs ht h]
        ring
      · simp [hp t ht]
    · simp [hp s hs]

theorem affine_fourth {p : Signal n} (hp : Low 1 p) :
    fourth p = 3*(mass p)^2 - 2*∑ s, (coef p s)^4 := by
  have he : fourth p = avg (fun x => p x * (p x * square p x)) := by
    exact avg_congr fun x => by unfold square; ring
  rw [he, planch]
  simp only [convolution p (square p), mul_sum, pair_term hp, sum_add_distrib, sum_ite_eq,
    mem_univ, ite_true]
  have hz (s) : (∑ t, 2 * coef p s ^ 2 * coef p t ^ 2) = 2 * coef p s ^ 2 * mass p := by
    rw [← mul_sum, parseval p]
  simp only [hz, mul_sub, sum_sub_distrib]
  simp_rw [show ∀ s, coef p s ^ 2 * (2 * coef p s ^ 2) = 2 * coef p s ^ 4 from
    fun s => by ring]
  rw [← sum_mul, ← mul_sum, ← sum_mul, ← mul_sum, ← parseval]
  ring

end BooleanFourierAndSunflowers.Cube
