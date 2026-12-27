import TuzaTriangleTransversal.TttBooks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace TuzaTriangleTransversal

variable {V : Type} [DecidableEq V] {F : Family (Edge V)}

def same (χ : V → Bool) : Edge V → Prop :=
  Sym2.lift ⟨fun x y => χ x = χ y,fun _ _ => propext eq_comm⟩

omit [DecidableEq V] in
theorem same_mk (χ : V → Bool) (x y : V) : same χ s(x,y) ↔ χ x = χ y := Iff.rfl

def flipAt (a : V) (χ : V → Bool) : V → Bool :=
  fun x => if x = a then !(χ x) else χ x

theorem flip_flip (a : V) (χ : V → Bool) : flipAt a (flipAt a χ) = χ := by
  funext x
  by_cases h : x = a <;> simp [flipAt,h]

theorem Triangles.clean (hf : Triangles F) : ∀ e ∈ supp F, ¬ Sym2.IsDiag e := by
  intro e he
  obtain ⟨t,ht,het⟩ := mem_supp.mp he
  obtain ⟨x,y,z,h₁,h₂,h₃,rfl⟩ := hf t ht
  rcases mem_face.mp het with rfl|rfl|rfl <;> simp [h₁,h₂,h₃]

variable [Fintype V]

noncomputable instance sameDec (χ : V → Bool) (e : Edge V) : Decidable (same χ e) :=
  Classical.propDecidable _

theorem half (e : Edge V) (he : ¬ Sym2.IsDiag e) :
    2 * (Finset.univ.filter (fun χ : V → Bool => same χ e)).card =
      Fintype.card (V → Bool) := by
  induction e using Sym2.ind with
  | _ a b =>
    have h : b ≠ a := fun h => he (Sym2.mk_isDiag_iff.mpr h.symm)
    let σ : (V → Bool) ≃ (V → Bool) := ⟨flipAt a,flipAt a,flip_flip a,flip_flip a⟩
    have eq : (Finset.univ.filter (fun χ : V → Bool => same χ s(a,b))).card =
        (Finset.univ.filter (fun χ : V → Bool => ¬ same χ s(a,b))).card := by
      apply Finset.card_equiv σ
      intro χ
      change _ ↔ flipAt a χ ∈ _
      simp [same_mk,flipAt,h]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun χ : V → Bool => same χ s(a,b))
    rw [← eq,← two_mul, Finset.card_univ] at hsum
    exact hsum

theorem cut (hf : Triangles F) (U : Finset (Edge V)) (hs : supp F ⊆ U) :
    2 * tau F ≤ U.card := by
  classical
  let L : Finset (V → Bool) := Finset.univ
  let B := supp F
  let C := fun χ : V → Bool => B.filter (same χ)
  have hχ : ∀ χ, Hits (C χ) F := by
    intro χ t ht hd
    have h : ∀ x y, s(x,y) ∈ t → χ x ≠ χ y := by
      intro x y hxy eq
      exact Finset.disjoint_left.mp hd hxy (Finset.mem_filter.mpr ⟨part_supp ht hxy,eq⟩)
    obtain ⟨x,y,z,_,_,_,rfl⟩ := hf t ht
    have h₁ := h x y (by simp [face])
    have h₂ := h x z (by simp [face])
    have h₃ := h y z (by simp [face])
    cases hx : χ x <;> cases hy : χ y <;> cases hz : χ z <;> grind
  have eq : ∑ χ ∈ L, 2 * (C χ).card = L.card * B.card := by
    simp only [C,Finset.card_filter,Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Nat.mul_comm L.card]
    apply Finset.sum_const_nat
    intro e he
    rw [← Finset.mul_sum, ← Finset.card_filter]
    exact half e (hf.clean e he)
  have h : ∑ _χ ∈ L, 2 * tau F ≤ ∑ χ ∈ L, 2 * (C χ).card :=
    Finset.sum_le_sum (fun χ _ => Nat.mul_le_mul_left _ (cover_le (hχ χ)))
  rw [eq, Finset.sum_const,smul_eq_mul] at h
  have hpos : 0 < L.card := Finset.card_pos.mpr ⟨fun _ => false, Finset.mem_univ _⟩
  exact (Nat.le_of_mul_le_mul_left h hpos).trans (Finset.card_le_card hs)

theorem cutMixed (hf : Triangles F) (B : Finset (Edge V))
    (h : ∀ t ∈ F, 2 ≤ (t ∩ B).card) :
    2 * tau F ≤ B.card + tau (F.filter (fun t => (t ∩ B).card = 2)) := by
  obtain ⟨D,hd,e⟩ := minimum (hf.proper.sub (Finset.filter_subset
    (fun t => (t ∩ B).card = 2) F))
  have hs : supp (rest F (D ∩ B)) ⊆ (B \ D) ∪ (D \ B) := by
    intro x hx
    obtain ⟨t,ht,hxt⟩ := mem_supp.mp hx
    obtain ⟨ht',dis⟩ := mem_rest.mp ht
    have hno : ∀ y ∈ t, y ∈ D → y ∉ B := fun y hy dy by' =>
      Finset.disjoint_left.mp dis hy (Finset.mem_inter.mpr ⟨dy,by'⟩)
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxB,fun dx => hno x hxt dx hxB⟩)
    have H := h t ht'
    have he := Finset.card_sdiff_add_card_inter t B
    rw [(hf t ht').size] at he
    have mx := Finset.mem_sdiff.mpr ⟨hxt,hxB⟩
    have hp := Finset.card_pos.mpr ⟨x,mx⟩
    obtain ⟨y,hy,dy⟩ := Finset.not_disjoint_iff.mp (hd t (Finset.mem_filter.mpr ⟨ht',by omega⟩))
    have eq := Finset.card_le_one.mp (show (t \ B).card ≤ 1 by omega)
      x mx y (Finset.mem_sdiff.mpr ⟨hy,hno y hy dy⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨eq.symm ▸ dy,hxB⟩)
  have hc := cut (hf.sub (rest_sub ..)) _ hs
  have := cut_le hf.proper (D ∩ B)
  have he := Finset.card_sdiff_add_card_inter D B
  have hb := Finset.card_sdiff_add_card_inter B D
  rw [Finset.inter_comm B D] at hb
  have := Finset.card_union_le (B \ D) (D \ B)
  omega

end TuzaTriangleTransversal
